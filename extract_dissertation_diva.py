"""
extract_dissertation_diva.py

Scans pages 2-6 of a dissertation PDF for the defence/spikblad page,
extracts metadata, and writes a DiVA MODS XML file.
"""

import re
import sys
import json
import csv
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Optional
from xml.etree.ElementTree import Element, SubElement
from urllib import request
from urllib.error import HTTPError, URLError

import pdfplumber

# ---------------------------------------------------------------------------
# XML namespaces
# ---------------------------------------------------------------------------
MODS_NS  = "http://www.loc.gov/mods/v3"
XLINK_NS = "http://www.w3.org/1999/xlink"
XSI_NS   = "http://www.w3.org/2001/XMLSchema-instance"

ET.register_namespace("",      MODS_NS)
ET.register_namespace("xlink", XLINK_NS)
ET.register_namespace("xsi",   XSI_NS)

NS  = f"{{{MODS_NS}}}"
XSI = f"{{{XSI_NS}}}"

ABSTRACT_MAX_CHARS = 10000
ABSTRACT_CHECK_PREFIX = "***CHECK!!*** "
ABSTRACT_END_HEADINGS = [
    "SAMMANFATTNING",
    "FÖRORD",
    "POPULÄRVETENSKAPLIG",
    "POPULÄRVETENSKAPLIG SAMMANFATTNING",
    "ABBREVIATIONS",
    "REFERENCES",
    "REFERENSLISTA",
    "LIST OF PUBLICATIONS",
    "LIST OF PAPERS",
    "INTRODUCTION",
    "Abstract",
    "Sammanfattning",
]

STRUCTURED_ABSTRACT_MARKERS = [
    "Background",
    "Aim",
    "Aims",
    "Objective",
    "Objectives",
    "Purpose",
    "Methods",
    "Method",
    "Materials and Methods",
    "Results",
    "Conclusion",
    "Conclusions",
    "Bakgrund",
    "Syfte",
    "Syften",
    "Metod",
    "Metoder",
    "Material och metod",
    "Material och metoder",
    "Resultat",
    "Slutsats",
    "Slutsatser",
]

PARAGRAPH_START_MARKERS = [
    "This study",
    "The study",
    "This thesis",
    "The thesis",
    "Study I",
    "Study II",
    "Study III",
    "Study IV",
    "The first article",
    "The second article",
    "The third article",
    "The empirical material",
    "The results",
    "To address",
    "There is",
    "Finally",
    "Taken together",
    "Through these investigations",
    "Denna avhandling",
    "Avhandlingen",
    "Studien",
    "Resultaten",
    "Den första artikeln",
    "Den andra artikeln",
    "Den tredje artikeln",
    "För att",
    "Fem teman",
    "Slutligen",
    "Sammanfattningsvis",
]

SWEPUB_CLASSIFY_URL = "https://bibliometri.swepub.kb.se/api/v1/classify"
SERIES_METADATA_CSV = Path(__file__).with_name("series_local_ids.csv")


def normalize_issn(value: str) -> str:
    """Normalize ISSN/eISSN values for lookup."""
    return re.sub(r"[^0-9X]", "", (value or "").upper())


def normalize_series_title(value: str) -> str:
    """Normalize series titles for case-insensitive fallback matching."""
    normalized = (value or "").casefold()
    normalized = normalized.replace("ö", "o").replace("ä", "a").replace("å", "a")
    normalized = re.sub(r"\s+", " ", normalized)
    return normalized.strip(" ,;:.")


def load_series_metadata(csv_path: Path) -> list[dict[str, object]]:
    """Load series metadata and optional aliases from CSV."""
    series_metadata = []
    with csv_path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle):
            # The CSV aliases column stores alternate titles separated by '|'.
            aliases = [alias.strip() for alias in (row.get("aliases") or "").split("|") if alias.strip()]
            series_metadata.append(
                {
                    "title": (row.get("title") or "").strip(),
                    "eissn": (row.get("eissn") or "").strip(),
                    "issn": (row.get("issn") or "").strip(),
                    "local_id": (row.get("local_id") or "").strip(),
                    "aliases": aliases,
                }
            )
    return series_metadata


SERIES_METADATA = load_series_metadata(SERIES_METADATA_CSV)


SERIES_LOCAL_ID_BY_ISSN = {}
SERIES_LOCAL_ID_BY_TITLE = {}
for series_metadata in SERIES_METADATA:
    SERIES_LOCAL_ID_BY_TITLE[normalize_series_title(series_metadata["title"])] = series_metadata["local_id"]
    for alias in series_metadata.get("aliases", []):
        SERIES_LOCAL_ID_BY_TITLE[normalize_series_title(alias)] = series_metadata["local_id"]
    for issn_value in (series_metadata["issn"], series_metadata["eissn"]):
        normalized_issn = normalize_issn(issn_value)
        if normalized_issn:
            SERIES_LOCAL_ID_BY_ISSN[normalized_issn] = series_metadata["local_id"]


def get_series_local_id(series_title: str, issn: str = "", eissn: str = "") -> str:
    """
    Resolve the local series identifier.

    Match by ISSN/eISSN first. Only fall back to title when the PDF contains no
    ISSN information at all.
    """
    pdf_issns = [normalize_issn(value) for value in (issn, eissn) if normalize_issn(value)]
    if pdf_issns:
        for pdf_issn in pdf_issns:
            local_id = SERIES_LOCAL_ID_BY_ISSN.get(pdf_issn)
            if local_id:
                return local_id
        return ""

    return SERIES_LOCAL_ID_BY_TITLE.get(normalize_series_title(series_title), "")


# ---------------------------------------------------------------------------
# PDF helpers
# ---------------------------------------------------------------------------

def fix_two_column_text(page, raw_text: str) -> str:
    """
    When the defence page has a two-column supervisor layout (Principal Supervisor
    and Co-Supervisor headings side by side), reconstruct it as two sequential
    single-column blocks using word x-positions.
    """
    if not re.search(r"Principal\s+Supervisor\s+Co-?Supervisor", raw_text, re.IGNORECASE):
        return raw_text

    words = page.extract_words()
    if not words:
        return raw_text

    page_mid = page.width / 2
    tol = 4  # pts tolerance for grouping words onto the same line

    # Group words into lines by y-position
    line_dict: dict[float, list] = {}
    for w in words:
        y = float(w["top"])
        bucket = next((b for b in line_dict if abs(y - b) <= tol), None)
        if bucket is None:
            bucket = y
        line_dict.setdefault(bucket, []).append(w)

    sorted_lines = [
        (y, sorted(ws, key=lambda w: float(w["x0"])))
        for y, ws in sorted(line_dict.items())
    ]

    def col_text(line_words, left: bool) -> str:
        filtered = [w for w in line_words if (float(w["x0"]) < page_mid) == left]
        return " ".join(w["text"] for w in sorted(filtered, key=lambda w: float(w["x0"]))).strip()

    # Find where the two-column section starts and ends
    two_col_start_y = None
    for y, lw in sorted_lines:
        if re.match(r"Principal\s*Supervisor", col_text(lw, True), re.IGNORECASE) and \
           re.match(r"Co-?Supervisor", col_text(lw, False), re.IGNORECASE):
            two_col_start_y = y
            break

    if two_col_start_y is None:
        return raw_text

    before, left_col, right_col, after = [], [], [], []
    in_two_col = False
    past_two_col = False

    for y, lw in sorted_lines:
        full = " ".join(w["text"] for w in lw)
        left  = col_text(lw, True)
        right = col_text(lw, False)

        if not in_two_col and not past_two_col and y < two_col_start_y:
            before.append(full)
            continue

        if not in_two_col and not past_two_col and y >= two_col_start_y:
            in_two_col = True

        if in_two_col:
            # End of two-col region: full-width single-column section heading
            if not right and re.match(r"Opponent|Examination\s+Board", left, re.IGNORECASE):
                in_two_col = False
                past_two_col = True
                after.append(full)
                continue
            if left:
                left_col.append(left)
            if right:
                right_col.append(right)
        else:
            after.append(full)

    return "\n".join(before + left_col + right_col + after)


def find_defence_page(pdf_path: Path) -> Optional[tuple[int, str]]:
    """Return (page_index, text) for the defence page if found on pages 2-6."""
    with pdfplumber.open(pdf_path) as pdf:
        for idx in range(1, 6):
            if idx < len(pdf.pages):
                page = pdf.pages[idx]
                text = page.extract_text() or ""
                if re.search(
                    r"thesis\s+will\s+be\s+defended|doctoral\s+degree|licentiate\s+degree",
                    text, re.IGNORECASE
                ):
                    text = fix_two_column_text(page, text)
                    return idx, text
    return None


def get_page_text(pdf_path: Path, page_index: int) -> str:
    """Return the text of a single page by 0-based index."""
    with pdfplumber.open(pdf_path) as pdf:
        if page_index < len(pdf.pages):
            return pdf.pages[page_index].extract_text() or ""
    return ""


def get_full_pdf_text(pdf_path: Path) -> str:
    """Return the full text from all pages in the PDF."""
    parts = []
    with pdfplumber.open(pdf_path) as pdf:
        for page in pdf.pages:
            parts.append(page.extract_text() or "")
    return "\n".join(parts)


def _normalize_font_name(font_name: str) -> str:
    """Remove subset prefixes like 'ABCDEE+' and normalize for comparisons."""
    if not font_name:
        return ""
    return font_name.split("+", 1)[-1].strip().lower()


def extract_title_subtitle_from_page_style(pdf_path: Path, page_index: int) -> Optional[tuple[str, str]]:
    """
    Attempt to split title/subtitle from the defence page by font/size changes.
    Returns (title, subtitle) or None if extraction is not possible.
    """
    with pdfplumber.open(pdf_path) as pdf:
        if page_index >= len(pdf.pages):
            return None
        page = pdf.pages[page_index]
        words = page.extract_words(extra_attrs=["fontname", "size"])

    if not words:
        return None

    tol = 3.0
    line_dict: dict[float, list] = {}
    for w in words:
        y = float(w["top"])
        bucket = next((b for b in line_dict if abs(y - b) <= tol), None)
        if bucket is None:
            bucket = y
        line_dict.setdefault(bucket, []).append(w)

    lines = []
    for y, ws in sorted(line_dict.items()):
        ws_sorted = sorted(ws, key=lambda w: float(w["x0"]))
        text = " ".join(w["text"] for w in ws_sorted).strip()
        if not text:
            continue
        style_count: dict[tuple[str, int], int] = {}
        for w in ws_sorted:
            style = (_normalize_font_name(w.get("fontname", "")), int(round(float(w.get("size", 0)))))
            style_count[style] = style_count.get(style, 0) + 1
        dominant_style = max(style_count.items(), key=lambda kv: kv[1])[0]
        lines.append({"text": text, "style": dominant_style, "y": y})

    if not lines:
        return None

    degree_idx = None
    for i, line in enumerate(lines):
        if re.search(r"thesis\s+for\s+(doctoral|licentiate)\s+degree", line["text"], re.IGNORECASE):
            degree_idx = i
            break
    if degree_idx is None:
        return None

    title_lines = [line for line in lines[:degree_idx] if line["text"]]
    if not title_lines:
        return None

    style_blocks = [{"style": title_lines[0]["style"], "lines": [title_lines[0]["text"]]}]
    for line in title_lines[1:]:
        if line["style"] == style_blocks[-1]["style"]:
            style_blocks[-1]["lines"].append(line["text"])
        else:
            style_blocks.append({"style": line["style"], "lines": [line["text"]]})

    if len(style_blocks) < 2:
        return (" ".join(l["text"] for l in title_lines).strip(), "")

    title = " ".join(style_blocks[0]["lines"]).strip()
    subtitle = " ".join(" ".join(block["lines"]) for block in style_blocks[1:]).strip()
    return (title, subtitle)


def parse_copyright_page(text: str) -> dict:
    """
    Parse the copyright page (the page right after the defence page).
    Returns a dict with: series, year, isbn_print, isbn_electronic,
    doi, issn, eissn.
    """
    data = {
        "series":          "",
        "year":            "",
        "isbn_print":      "",
        "isbn_electronic": "",
        "doi":             "",
        "issn":            "",
        "eissn":           "",
    }

    lines = [l.strip() for l in text.splitlines() if l.strip()]

    # --- Series: lines at the top before any Copyright / ISBN / DOI line ---
    series_lines = []
    for line in lines:
        if re.match(r"copyright|isbn|doi|issn|print:|cover", line, re.IGNORECASE):
            break
        series_lines.append(line)
    if series_lines:
        data["series"] = " ".join(series_lines)

    # --- Year ---------------------------------------------------------------
    # Primary: first 4-digit 20xx year after 'copyright' or '©'.
    marker_match = re.search(r"copyright|©", text or "", re.IGNORECASE)
    if marker_match:
        m = re.search(r"\b(20\d{2})\b", (text or "")[marker_match.end():])
        if m:
            data["year"] = m.group(1)

    # Fallback: first 4-digit 20xx year found anywhere on the page.
    if not data["year"]:
        for line in lines:
            m = re.search(r"\b(20\d{2})\b", line)
            if m:
                data["year"] = m.group(1)
                break

    # --- ISBNs -------------------------------------------------------------
    for line in lines:
        m = re.match(r"ISBN\s+([\d\-X]+)\s*\(print\)", line, re.IGNORECASE)
        if m:
            data["isbn_print"] = m.group(1)
            continue
        m = re.match(r"ISBN\s+([\d\-X]+)\s*\((?:pdf|electronic|online)\)", line, re.IGNORECASE)
        if m:
            data["isbn_electronic"] = m.group(1)
            continue

    # --- DOI ---------------------------------------------------------------
    for line in lines:
        m = re.match(r"DOI\s+(10\.\S+)", line, re.IGNORECASE)
        if m:
            data["doi"] = m.group(1)
            break

    # --- ISSN / eISSN ------------------------------------------------------
    for line in lines:
        m = re.match(r"ISSN\s+([\d\-X]+)\s*\(print\)", line, re.IGNORECASE)
        if m:
            data["issn"] = m.group(1)
            continue
        m = re.match(r"(?:eISSN|ISSN\s+(?:online|electronic))\s+([\d\-X]+)", line, re.IGNORECASE)
        if m:
            data["eissn"] = m.group(1)
            continue
        # bare ISSN line: "ISSN 1234-5678"
        m = re.match(r"ISSN\s+([\d\-X]+)$", line, re.IGNORECASE)
        if m and not data["issn"]:
            data["issn"] = m.group(1)

    return data


def split_series_title_and_issue(series: str) -> tuple[str, str]:
    """
    Split a series string into (clean_title, issue_number).

    Rules:
    - Extract issue numbers like '2024:13' or 'No 35' / 'nr 29'.
    - Remove 'No'/'nr' from the title.
    - Ignore standalone years such as '2024' when not followed by ':'.
    - Once an issue number is found, discard trailing noise from the series line.
    """
    if not series:
        return "", ""

    # Keep only the actual series title when the line also contains a
    # historical list (e.g. starts at "Tidigare utkomna ...").
    split_marker = re.search(r"\btidigare\s+utkomna\b", series, re.IGNORECASE)
    series_clean = series[:split_marker.start()].rstrip(" ,;:") if split_marker else series

    year_issue = re.search(r"\b((?:19|20)\d{2}:\d+)\b", series_clean)
    numbered_issue = re.search(r"\b(?:No|nr)\s+(\d+)\b", series_clean, re.IGNORECASE)

    match = None
    issue = ""
    if year_issue and numbered_issue:
        if year_issue.start() <= numbered_issue.start():
            match = year_issue
            issue = year_issue.group(1)
        else:
            match = numbered_issue
            issue = numbered_issue.group(1)
    elif year_issue:
        match = year_issue
        issue = year_issue.group(1)
    elif numbered_issue:
        match = numbered_issue
        issue = numbered_issue.group(1)

    if not match:
        return series_clean.strip(), ""

    # Keep only the title text before the extracted issue number.
    title = series_clean[:match.start()].rstrip(" ,;:")
    return title, issue


def clean_section_text(text: str, max_chars: Optional[int] = None) -> str:
    """
    Normalize section text, remove standalone page numbers, and preserve paragraph
    breaks while removing single line breaks inside paragraphs.
    """
    def is_page_number(line: str) -> bool:
        return bool(re.match(r"^\d{1,3}$", line))

    def is_structured_abstract_marker(line: str) -> bool:
        return line in STRUCTURED_ABSTRACT_MARKERS

    def apply_inline_structured_breaks(value: str) -> str:
        if not value:
            return value

        markers = sorted(STRUCTURED_ABSTRACT_MARKERS, key=len, reverse=True)
        marker_pattern = r"(?:" + "|".join(re.escape(marker) for marker in markers) + r")"
        found_markers = {
            match.group(1)
            for match in re.finditer(rf"(?:^|(?<=[.!?])\s+)({marker_pattern})\b", value)
        }
        if len(found_markers) < 2:
            return value

        pattern = rf"(?<=[.!?])\s+(?=(?:{marker_pattern})\b)"
        return re.sub(pattern, "\n\n", value)

    def should_start_new_paragraph(previous_line: str, current_line: str, median_line_length: int) -> bool:
        previous = previous_line.strip()
        current = current_line.strip()
        if not previous or not current:
            return False
        if not re.search(r"[.!?][\]')\"”’]*$", previous):
            return False
        if not re.match(r"^[A-ZÅÄÖÉÀÈÍÓÚÄÖÅ“\"'(\[]", current):
            return False

        marker_match = any(current.startswith(marker) for marker in PARAGRAPH_START_MARKERS)
        short_previous_line = len(previous) < max(45, int(median_line_length * 0.72))
        return marker_match or short_previous_line

    raw_lines = text.splitlines()
    filtered_lines = []
    for index, raw_line in enumerate(raw_lines):
        line = raw_line.strip()

        if is_page_number(line):
            continue

        if not line:
            prev_nonempty = next((raw_lines[i].strip() for i in range(index - 1, -1, -1) if raw_lines[i].strip()), "")
            next_nonempty = next((raw_lines[i].strip() for i in range(index + 1, len(raw_lines)) if raw_lines[i].strip()), "")
            if is_page_number(prev_nonempty) or is_page_number(next_nonempty):
                continue

        filtered_lines.append(raw_line)

    line_lengths = [len(line.strip()) for line in filtered_lines if line.strip() and len(line.strip()) >= 20]
    median_line_length = sorted(line_lengths)[len(line_lengths) // 2] if line_lengths else 80

    paragraphs = []
    current = []

    for raw_line in filtered_lines:
        line = raw_line.strip()

        # Paragraph boundary
        if not line:
            if current:
                paragraphs.append(" ".join(current))
                current = []
            continue

        if is_structured_abstract_marker(line):
            if current:
                paragraphs.append(" ".join(current))
            current = [line]
            continue

        if current and should_start_new_paragraph(current[-1], line, median_line_length):
            paragraphs.append(" ".join(current))
            current = [line]
            continue

        current.append(line)

    if current:
        paragraphs.append(" ".join(current))

    cleaned = "\n\n".join(re.sub(r"\s+", " ", p).strip() for p in paragraphs if p.strip())
    cleaned = apply_inline_structured_breaks(cleaned)

    if max_chars is not None and len(cleaned) >= max_chars:
        keep = max(0, max_chars - len(ABSTRACT_CHECK_PREFIX))
        cleaned = ABSTRACT_CHECK_PREFIX + cleaned[:keep].rstrip()

    return cleaned


def append_abstract_paragraphs(parent: Element, text: str) -> None:
    """Append abstract text as escaped pseudo-HTML tags in element text."""
    paragraphs = [paragraph.strip() for paragraph in text.split("\n\n") if paragraph.strip()]
    if not paragraphs and text.strip():
        paragraphs = [text.strip()]

    fragments = []

    for paragraph in paragraphs:
        bullet_count = paragraph.count("•")
        if bullet_count > 1:
            bullet_parts = [part.strip() for part in re.split(r"\s*•\s*", paragraph) if part.strip()]
            if bullet_parts:
                leading_text = bullet_parts[0]
                list_items = bullet_parts[1:]
                if leading_text:
                    fragments.append(f"<p>{leading_text}</p>")
                if list_items:
                    fragments.append("<ul>")
                    for item in list_items:
                        fragments.append(f"<li>{item}</li>")
                    fragments.append("</ul>")
                    continue

        fragments.append(f"<p>{paragraph}</p>")

    parent.text = "".join(fragments)


def extract_raw_section_between_headings(text: str, start_heading: str, end_headings: list[str]) -> str:
    """Extract raw text between uppercase heading lines without additional cleanup."""
    start_pattern = rf"(?m)^\s*{re.escape(start_heading)}\s*$"
    start_match = re.search(start_pattern, text)
    if not start_match:
        return ""

    remaining = text[start_match.end():]
    end_pattern = rf"(?m)^\s*(?:{'|'.join(re.escape(h) for h in end_headings)})(?:\b|\s|:).*$"
    end_match = re.search(end_pattern, remaining)
    return remaining[:end_match.start()] if end_match else remaining


def split_abstract_and_keywords(section_raw: str) -> tuple[str, list[dict]]:
    """
    Split an abstract section into abstract body and extracted keywords.
    Keywords are detected by 'Keywords:', 'Key words:' or 'Nyckelord:' (case-insensitive).
    """
    marker_re = re.compile(r"\b(?P<label>keywords|key\s+words|nyckelord):", re.IGNORECASE)
    m = marker_re.search(section_raw)
    if not m:
        return clean_section_text(section_raw, max_chars=ABSTRACT_MAX_CHARS), []

    abstract_part = section_raw[:m.start()]
    keywords_part = section_raw[m.end():]
    marker = m.group("label").lower()
    lang = "swe" if "nyckelord" in marker else "eng"

    # Capture only the immediate keyword block after the marker.
    # Stop at blank line, heading-like line, or when a line ends in '.'.
    collected_lines = []
    for raw_line in keywords_part.splitlines():
        line = raw_line.strip()
        if not line:
            if collected_lines:
                break
            continue
        if collected_lines and re.match(r"^[A-ZÅÄÖ0-9][A-ZÅÄÖ0-9\s\-]{3,}$", line):
            break
        collected_lines.append(line)
        if line.endswith("."):
            break

    normalized = " ".join(collected_lines)
    chunks = re.split(r"[,;]", normalized)
    keywords = []
    seen = set()
    for chunk in chunks:
        kw = chunk.strip()
        kw = re.sub(r"[.]+$", "", kw).strip()
        if not kw:
            continue
        # Guard against false positives where marker appears in body text.
        if len(chunks) <= 1 and len(kw.split()) > 8:
            return clean_section_text(section_raw, max_chars=ABSTRACT_MAX_CHARS), []
        key = (lang, kw.casefold())
        if key in seen:
            continue
        seen.add(key)
        keywords.append({"lang": lang, "topic": kw})

    return clean_section_text(abstract_part, max_chars=ABSTRACT_MAX_CHARS), keywords


def classify_hsv_subject(title: str, abstract: str) -> str:
    """
    Classify subject via SwePub API based on title + abstract.
    Returns an HSV code string, or empty string if unavailable.
    """
    if not title and not abstract:
        return ""

    payload = {
        "abstract": abstract or "",
        "keywords": "",
        "classes": 1,
        "level": 5,
        "title": title or "",
    }

    for level in (5, 3):
        payload["level"] = level
        try:
            req = request.Request(
                SWEPUB_CLASSIFY_URL,
                data=json.dumps(payload).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with request.urlopen(req, timeout=20) as resp:
                result = json.loads(resp.read().decode("utf-8"))
        except (HTTPError, URLError, TimeoutError, json.JSONDecodeError):
            continue

        suggestions = result.get("suggestions", [])
        if suggestions:
            best = max(suggestions, key=lambda s: s.get("_score", 0))
            return str(best.get("code", "")).strip()

    return ""


def extract_section_between_headings(text: str, start_heading: str, end_headings: list[str]) -> str:
    """
    Extract text between uppercase heading lines.
    Example: ABSTRACT -> SAMMANFATTNING/INTRODUCTION.
    """
    section = extract_raw_section_between_headings(text, start_heading, end_headings)
    return clean_section_text(section, max_chars=ABSTRACT_MAX_CHARS)


# ---------------------------------------------------------------------------
# Parsing logic
# ---------------------------------------------------------------------------

MONTH_MAP = {
    "january": 1, "february": 2, "march": 3, "april": 4,
    "may": 5, "june": 6, "july": 7, "august": 8,
    "september": 9, "october": 10, "november": 11, "december": 12,
}

SECTION_PATTERNS = {
    "principal_supervisor": r"^principal\s+supervisor",
    "co_supervisor":        r"^co-?supervisor",
    "opponent":             r"^opponent",
    "examination_board":    r"^examination\s+board",
}

# Academic title prefixes that may appear before a person's name
TITLE_PREFIX = re.compile(
    r"^(?:Professor|Associate Professor|Assistant Professor|Adjunct Professor|"
    r"Senior Professor|Senior Associate Professor|Docent|"
    r"Senior Scientist|Prof\.|Dr\.)\s*,?\s*",
    re.IGNORECASE,
)


def strip_academic_title(name: str) -> str:
    return TITLE_PREFIX.sub("", name).strip()


def split_name(full_name: str) -> tuple[str, str]:
    """'Firstname Lastname' → (given, family). Last space-word = family."""
    parts = full_name.strip().split()
    if not parts:
        return "", ""
    if len(parts) == 1:
        return "", parts[0]
    return " ".join(parts[:-1]), parts[-1]


def parse_date_iso(day_str: str, time_str: str, year: Optional[int] = None) -> str:
    """Convert 'May 3' + '10:15' → '2024-05-03T10:15:00'. Year=9999 if unknown."""
    if not day_str:
        return ""
    parts = day_str.strip().split()
    month = MONTH_MAP.get(parts[0].lower(), 0)
    day = int(parts[1]) if len(parts) > 1 else 0
    if not month or not day:
        return ""
    yr = year or 9999
    if time_str:
        tp = re.split(r"[.:]", time_str)
        hour, minute = int(tp[0]), int(tp[1]) if len(tp) > 1 else 0
    else:
        hour, minute = 0, 0
    return f"{yr:04d}-{month:02d}-{day:02d}T{hour:02d}:{minute:02d}:00"


_AFFILIATION_KW = re.compile(
    r"institute|department|faculty|centre|center|school|studies|new centre"
    r"|medicine|pathology|biology|chemistry|microbiology|science|periodont"
    r"|hospital|clinic|division|section|university|universit|college|högskola",
    re.IGNORECASE,
)

_NAME_RE = re.compile(r"^[A-ZÄÅÖÉÀÜ][A-Za-zäåöéàü\-]+ [A-ZÄÅÖÉÀÜ]", re.UNICODE)


def _looks_like_name(line: str) -> bool:
    """Heuristic: starts with two TitleCase words and is not an affiliation string."""
    if _AFFILIATION_KW.search(line):
        return False
    if re.search(r"\b(?:AB|Ltd|LLC|Inc|Corp|GmbH|Company|Kompetens|Competence)\b", line, re.IGNORECASE):
        return False
    name_stripped = strip_academic_title(line)
    return len(name_stripped.split()) >= 2 and bool(_NAME_RE.match(name_stripped))


def _clean_name(name: str) -> str:
    """Remove footnote superscript markers like '1,2' or trailing digits."""
    return re.sub(r"\d[\d,]*$", "", name).strip()


def _normalize_name_line(line: str) -> str:
    """
    Normalize person line before splitting given/family.
    Keeps only the name part when role/credential text follows after a comma,
    e.g. "Monica Larsson, Senior lecturer, PhD" -> "Monica Larsson".
    """
    candidate = strip_academic_title(line).strip()
    if "," in candidate:
        first_part = candidate.split(",", 1)[0].strip()
        if _looks_like_name(first_part):
            candidate = first_part
    return _clean_name(candidate)


def _split_compound_person_names(name: str) -> list[str]:
    """
    Split person names joined by 'and', '&' or 'och'.
    Example: 'Malin Axelsson and Margareta Rämgård' ->
    ['Malin Axelsson', 'Margareta Rämgård'].
    """
    parts = [p.strip() for p in re.split(r"\s+(?:and|och|&)\s+", name, flags=re.IGNORECASE) if p.strip()]
    if len(parts) <= 1:
        return [name]

    # If a split part only has one token (e.g. "Malin"), inherit surname from
    # the last full part when possible (e.g. "Margareta Rämgård" -> "Malin Rämgård").
    inherited_surname = ""
    last_tokens = parts[-1].split()
    if len(last_tokens) >= 2:
        inherited_surname = last_tokens[-1]

    out = []
    for p in parts:
        tokens = p.split()
        if len(tokens) == 1 and inherited_surname:
            p = f"{p} {inherited_surname}"
        out.append(p)
    return out


def _is_title_line(line: str) -> bool:
    """Return True if the entire line is an academic title prefix (not a name)."""
    stripped = TITLE_PREFIX.sub("", line).strip()
    # A pure title line becomes empty (or near-empty) after stripping
    return stripped == "" or re.match(r"^(ph\.?d\.?|dr\.?)$", stripped, re.IGNORECASE) is not None


def extract_person_block(lines: list[str]) -> list[dict]:
    """
    Parse a block of lines into person dicts {given, family, university, department}.
    Handles academic title prefixes on name lines and skips lone-word continuation lines.
    """
    people = []
    i = 0
    while i < len(lines):
        # Skip standalone academic title lines (e.g. "Associate Professor" alone)
        if _is_title_line(lines[i]):
            i += 1
            continue

        # Strip known academic title prefixes and require at least two name tokens
        name_stripped = _normalize_name_line(lines[i])
        if not _looks_like_name(name_stripped):
            i += 1
            continue

        name_variants = _split_compound_person_names(name_stripped)
        i += 1

        # Skip any standalone title lines that appear between name and university
        while i < len(lines) and _is_title_line(lines[i]):
            i += 1

        # University: next non-title, non-name line
        university = ""
        department = ""

        if i < len(lines) and not _is_title_line(lines[i]) and not _looks_like_name(lines[i]):
            university = lines[i]
            i += 1
            # Strip leading footnote number (e.g. "1 Oslo Metropolitan University,")
            university = re.sub(r"^\d+\s+", "", university).strip().rstrip(",")

        # Department: next line matching affiliation keywords
        if i < len(lines) and _AFFILIATION_KW.search(lines[i]):
            department = lines[i]
            i += 1

        # Consume any remaining affiliation continuation lines
        while i < len(lines) and not _looks_like_name(lines[i]) and not _is_title_line(lines[i]):
            i += 1

        for full_name in name_variants:
            if not _looks_like_name(full_name):
                continue
            given, family = split_name(full_name)
            if not family:
                continue
            people.append(
                {
                    "given": given,
                    "family": family,
                    "university": university,
                    "department": department,
                }
            )

    return people


def parse_defence_page(text: str) -> dict:
    """Parse a defence/spikblad page into a structured dict."""
    lines = [l.strip() for l in text.splitlines() if l.strip()]

    result = {
        "title":                "",
        "subtitle":             "",
        "degree_type":          "",
        "author_given":         "",
        "author_family":        "",
        "venue":                "",
        "defence_day":          "",   # e.g. "May 3"
        "defence_time":         "",   # e.g. "10:15"
        "principal_supervisor": [],
        "co_supervisors":       [],
        "opponent":             [],
    }

    # --- Degree type line -------------------------------------------------
    degree_idx = None
    for i, line in enumerate(lines):
        if re.search(r"thesis\s+for\s+(doctoral|licentiate)\s+degree", line, re.IGNORECASE):
            degree_idx = i
            result["degree_type"] = line
            break

    if degree_idx is None:
        return result

    # --- Title (lines before "Thesis for Doctoral Degree") ----------------
    title_raw = " ".join(lines[:degree_idx])
    # Attempt title/subtitle split on ': '
    m = re.match(r"^(.+?):\s+(.+)$", title_raw)
    if m:
        result["title"]    = m.group(1).strip()
        result["subtitle"] = m.group(2).strip()
    else:
        result["title"] = title_raw

    # --- Author -----------------------------------------------------------
    for line in lines[degree_idx:]:
        m = re.match(r"^By\s+(.+)$", line, re.IGNORECASE)
        if m:
            result["author_given"], result["author_family"] = split_name(m.group(1))
            break

    # --- Venue and date ---------------------------------------------------
    for i, line in enumerate(lines):
        # Accept variants such as:
        # - "The thesis will be defended in public at ..."
        # - "The thesis will be defended in public in ..."
        # - "Public thesis defense in ..."
        # - "Public thesis defence in ..."
        m = re.search(
            r"(?:defended in public(?:\s+(?:at|in))?|public thesis defen[cs]e in)\s*(?:,\s*)?(.+)?",
            line,
            re.IGNORECASE,
        )
        if m:
            venue_parts = [m.group(1).strip()] if m.group(1) else []
            for j in range(i + 1, min(i + 6, len(lines))):
                next_line = lines[j]
                if re.search(
                    r"\b(monday|tuesday|wednesday|thursday|friday|saturday|sunday)\b",
                    next_line, re.IGNORECASE
                ):
                    # Date line — may start with "On Thursday," or just "Friday,"
                    dm = re.search(
                        r"(january|february|march|april|may|june|july|august"
                        r"|september|october|november|december)\s+(\d{1,2})(?:st|nd|rd|th)?\b",
                        next_line, re.IGNORECASE
                    )
                    if dm:
                        result["defence_day"] = f"{dm.group(1)} {dm.group(2)}"
                    else:
                        dm = re.search(
                            r"(\d{1,2})(?:st|nd|rd|th)?\s+of\s+"
                            r"(january|february|march|april|may|june|july|august"
                            r"|september|october|november|december)",
                            next_line,
                            re.IGNORECASE,
                        )
                        if dm:
                            result["defence_day"] = f"{dm.group(2)} {dm.group(1)}"
                    # Accept both "10:15" and "9.15"
                    tm = re.search(r"at\s+(\d{1,2})[.:](\d{2})", next_line, re.IGNORECASE)
                    if tm:
                        result["defence_time"] = f"{tm.group(1)}:{tm.group(2)}"
                    break
                else:
                    venue_parts.append(next_line)
            result["venue"] = normalize_venue(", ".join(p for p in venue_parts if p))
            break

    # --- Find ALL section boundaries (preserve duplicate headings) --------
    # Use a list of (key, line_index) to handle e.g. multiple Co-Supervisor blocks
    section_list: list[tuple[str, int]] = []
    for i, line in enumerate(lines):
        for key, pattern in SECTION_PATTERNS.items():
            if re.match(pattern, line, re.IGNORECASE):
                section_list.append((key, i))
    section_list.sort(key=lambda x: x[1])

    def block_end(pos: int) -> int:
        """Line index of the next section heading after position `pos` in section_list."""
        return section_list[pos + 1][1] if pos + 1 < len(section_list) else len(lines)

    # --- Extract people per section ---------------------------------------
    for pos, (key, line_idx) in enumerate(section_list):
        block = lines[line_idx + 1 : block_end(pos)]
        people = extract_person_block(block)
        if key == "principal_supervisor":
            result["principal_supervisor"].extend(people)
        elif key == "co_supervisor":
            result["co_supervisors"].extend(people)
        elif key == "opponent":
            result["opponent"].extend(people)

    return result


# ---------------------------------------------------------------------------
# XML builder
# ---------------------------------------------------------------------------

def add_genre(parent: Element, authority: str, g_type: str, value: str, lang: str = None):
    attrs = {"authority": authority, "type": g_type}
    if lang:
        attrs["lang"] = lang
    SubElement(parent, f"{NS}genre", attrs).text = value


def add_name(parent: Element, given: str, family: str, role_code: str, affiliation: str = ""):
    name_el = SubElement(parent, f"{NS}name", {"type": "personal"})
    SubElement(name_el, f"{NS}namePart", {"type": "family"}).text = family
    SubElement(name_el, f"{NS}namePart", {"type": "given"}).text = given
    role_el = SubElement(name_el, f"{NS}role")
    SubElement(role_el, f"{NS}roleTerm", {"type": "code", "authority": "marcrelator"}).text = role_code
    if affiliation:
        SubElement(name_el, f"{NS}affiliation").text = affiliation


def normalize_affiliation(affiliation: str) -> str:
    """Normalize affiliation separators and spacing for XML output."""
    if not affiliation:
        return ""
    # Use ';' between multiple affiliations instead of '|'.
    out = affiliation.replace("|", ";")
    out = re.sub(r"\s*;\s*", "; ", out)
    out = re.sub(r"\s{2,}", " ", out).strip(" ,;")
    return out


def normalize_venue(venue: str) -> str:
    """Normalize venue separators, duplicate punctuation, and whitespace."""
    if not venue:
        return ""

    out = venue.replace("\n", " ")
    out = re.sub(r"\s*,\s*", ", ", out)
    out = re.sub(r"(?:,\s*){2,}", ", ", out)
    out = re.sub(r"\s{2,}", " ", out)
    out = out.strip(" ,.;")
    return out


def detect_title_language(title: str) -> str:
    """
    Lightweight heuristic for title language.
    Returns MODS language code: 'swe' or 'eng'.
    """
    if not title:
        return "eng"

    t = title.strip()
    lower = t.lower()

    # Strong signal: Swedish-specific letters.
    if re.search(r"[åä]", lower):
        return "swe"

    # Weak signal: common Swedish function words.
    swe_words = {
        "och", "det", "den", "en", "ett", "av", "för", "i", "på", "med", "som", "till"
    }
    tokens = re.findall(r"[a-zA-ZåäöÅÄÖ]+", lower)
    if not tokens:
        return "eng"

    hits = sum(1 for tok in tokens if tok in swe_words)
    if hits >= 2 or (hits >= 1 and len(tokens) <= 6):
        return "swe"

    return "eng"


def build_mods_record(data: dict) -> Element:
    """Build and return a bare <mods> Element (no wrapping modsCollection)."""
    mods = Element(
        f"{NS}mods",
        {
            "version": "3.7",
            f"{XSI}schemaLocation": f"{MODS_NS} http://www.loc.gov/standards/mods/v3/mods-3-7.xsd",
        },
    )

    # Genre
    is_licentiate = bool(re.search(r"licentiate|\(\s*lic\s*\)", data.get("degree_type", ""), re.IGNORECASE))

    add_genre(mods, "diva",  "contentTypeCode",      "science")
    add_genre(mods, "svep",  "contentType",           "vet")
    add_genre(mods, "diva",  "contentType",           "Other academic",                    lang="eng")
    add_genre(mods, "diva",  "contentType",           "Övrigt vetenskapligt",              lang="swe")
    if is_licentiate:
        add_genre(mods, "diva", "publicationTypeCode", "comprehensiveLicentiateThesis")
        add_genre(mods, "svep", "publicationType", "lic")
        add_genre(mods, "diva", "publicationType", "Licentiate thesis, comprehensive summary", lang="eng")
        add_genre(mods, "diva", "publicationType", "Licentiatavhandling, sammanläggning", lang="swe")
    else:
        add_genre(mods, "diva",  "publicationTypeCode",   "comprehensiveDoctoralThesis")
        add_genre(mods, "svep",  "publicationType",       "dok")
        add_genre(mods, "diva",  "publicationType",       "Doctoral thesis, comprehensive summary", lang="eng")
        add_genre(mods, "diva",  "publicationType",       "Doktorsavhandling, sammanläggning", lang="swe")
    add_genre(mods, "kev",   "publicationType",       "dissertation",                      lang="eng")

    # Author
    if data["author_family"] or data["author_given"]:
        add_name(mods, data["author_given"], data["author_family"], "aut")

    # Principal supervisor(s)
    for sup in data["principal_supervisor"]:
        affil = sup["university"]
        if sup["department"]:
            affil += f", {sup['department']}"
        affil = normalize_affiliation(affil)
        add_name(mods, sup["given"], sup["family"], "ths", affiliation=affil)

    # Co-supervisor(s)
    for sup in data["co_supervisors"]:
        affil = sup["university"]
        if sup["department"]:
            affil += f", {sup['department']}"
        affil = normalize_affiliation(affil)
        add_name(mods, sup["given"], sup["family"], "ths", affiliation=affil)

    # Opponent(s)
    for opp in data["opponent"]:
        add_name(mods, opp["given"], opp["family"], "opn", affiliation=normalize_affiliation(opp["university"]))

    # Title
    title_lang = data.get("title_lang") or detect_title_language(data.get("title", ""))
    title_info = SubElement(mods, f"{NS}titleInfo", {"lang": title_lang})
    SubElement(title_info, f"{NS}title").text = data["title"]
    if data["subtitle"]:
        SubElement(title_info, f"{NS}subTitle").text = data["subtitle"]

    # Match defence language to title language.
    language_defence = SubElement(mods, f"{NS}language", {"objectPart": "defence"})
    SubElement(
        language_defence,
        f"{NS}languageTerm",
        {"type": "code", "authority": "iso639-2b"},
    ).text = title_lang

    # Abstracts
    if data.get("abstract_en"):
        abstract_en = SubElement(mods, f"{NS}abstract", {"lang": "eng"})
        append_abstract_paragraphs(abstract_en, data["abstract_en"])
    if data.get("abstract_sv"):
        abstract_sv = SubElement(mods, f"{NS}abstract", {"lang": "swe"})
        append_abstract_paragraphs(abstract_sv, data["abstract_sv"])

    # Keywords extracted from abstract keyword markers.
    for kw in data.get("keywords", []):
        subject = SubElement(mods, f"{NS}subject", {"lang": kw["lang"]})
        SubElement(subject, f"{NS}topic").text = kw["topic"]

    # SwePub HSV subject classification from title + abstract.
    if data.get("hsv_code"):
        SubElement(
            mods,
            f"{NS}subject",
            {
                "lang": "eng",
                "authority": "hsv",
                f"{{{XLINK_NS}}}href": data["hsv_code"],
            },
        )

    # Venue note
    if data["venue"]:
        venue_text = normalize_venue(data["venue"])
        venue_text = venue_text.replace(",", "")
        venue_text = re.sub(r"\s{2,}", " ", venue_text).strip()
        SubElement(mods, f"{NS}note", {"type": "venue"}).text = venue_text

    # OriginInfo: place, publisher, year, defence date
    origin = SubElement(mods, f"{NS}originInfo")
    place_el = SubElement(origin, f"{NS}place")
    SubElement(place_el, f"{NS}placeTerm").text = "Malmö"
    SubElement(origin, f"{NS}publisher").text = "Malmö University Press"
    if data.get("year"):
        SubElement(origin, f"{NS}dateIssued").text = data["year"]
    if data.get("defence_date"):
        SubElement(origin, f"{NS}dateOther", {"type": "defence"}).text = data["defence_date"]

    # Identifiers
    if data.get("isbn_print"):
        SubElement(mods, f"{NS}identifier", {"type": "isbn", "displayLabel": "print"}).text = data["isbn_print"]
    if data.get("isbn_electronic"):
        SubElement(mods, f"{NS}identifier", {"type": "isbn", "displayLabel": "electronic"}).text = data["isbn_electronic"]
    if data.get("doi"):
        SubElement(mods, f"{NS}identifier", {"type": "doi"}).text = data["doi"]

    # Series (relatedItem)
    if data.get("series"):
        series_title, series_issue = split_series_title_and_issue(data["series"])
        series_local_id = get_series_local_id(series_title or data["series"], data.get("issn", ""), data.get("eissn", ""))
        related = SubElement(mods, f"{NS}relatedItem", {"type": "series"})
        ti = SubElement(related, f"{NS}titleInfo")
        SubElement(ti, f"{NS}title").text = series_title or data["series"]
        if series_local_id:
            SubElement(related, f"{NS}identifier", {"type": "local"}).text = series_local_id
        if series_issue:
            SubElement(related, f"{NS}identifier", {"type": "issue number"}).text = series_issue
        if data.get("issn"):
            SubElement(related, f"{NS}identifier", {"type": "issn"}).text = data["issn"]
        if data.get("eissn"):
            SubElement(related, f"{NS}identifier", {"type": "eissn"}).text = data["eissn"]

    return mods


# ---------------------------------------------------------------------------
# Data extraction (shared between single-file and folder modes)
# ---------------------------------------------------------------------------

def extract_data_from_pdf(path: Path) -> Optional[dict]:
    """Extract all metadata from a dissertation PDF. Returns None if no defence page found."""
    result = find_defence_page(path)
    if result is None:
        return None

    page_idx, defence_text = result
    data = parse_defence_page(defence_text)

    # Prefer style-aware title/subtitle split when the PDF typography is usable.
    styled_title = extract_title_subtitle_from_page_style(path, page_idx)
    if styled_title:
        title, subtitle = styled_title
        if title:
            data["title"] = title
        if subtitle:
            data["subtitle"] = subtitle

    # Full-text abstracts
    full_text = get_full_pdf_text(path)
    data["keywords"] = []
    abstract_en_raw = extract_raw_section_between_headings(
        full_text,
        start_heading="ABSTRACT",
        end_headings=ABSTRACT_END_HEADINGS,
    )
    if not abstract_en_raw:
        abstract_en_raw = extract_raw_section_between_headings(
            full_text,
            start_heading="Abstract",
            end_headings=ABSTRACT_END_HEADINGS,
        )
    data["abstract_en"], en_keywords = split_abstract_and_keywords(abstract_en_raw)
    data["keywords"].extend(en_keywords)

    # Swedish abstract can be headed by either variant.
    abstract_sv_raw = extract_raw_section_between_headings(
        full_text,
        start_heading="POPULÄRVETENSKAPLIG SAMMANFATTNING",
        end_headings=ABSTRACT_END_HEADINGS,
    )
    if not abstract_sv_raw:
        abstract_sv_raw = extract_raw_section_between_headings(
            full_text,
            start_heading="Populärvetenskaplig sammanfattning",
            end_headings=ABSTRACT_END_HEADINGS,
        )
    if not abstract_sv_raw:
        abstract_sv_raw = extract_raw_section_between_headings(
            full_text,
            start_heading="SAMMANFATTNING",
            end_headings=ABSTRACT_END_HEADINGS,
        )
    if not abstract_sv_raw:
        abstract_sv_raw = extract_raw_section_between_headings(
            full_text,
            start_heading="Sammanfattning",
            end_headings=ABSTRACT_END_HEADINGS,
        )
    data["abstract_sv"], sv_keywords = split_abstract_and_keywords(abstract_sv_raw)
    data["keywords"].extend(sv_keywords)

    # SwePub HSV classification uses the same title/abstract content that is written to XML.
    classify_title = data.get("title", "")
    if data.get("subtitle"):
        classify_title = f"{classify_title}: {data['subtitle']}"
    classify_abstract = data.get("abstract_en") or data.get("abstract_sv") or ""
    data["hsv_code"] = classify_hsv_subject(classify_title, classify_abstract)

    # Copyright page
    copyright_text = get_page_text(path, page_idx + 1)
    cp = parse_copyright_page(copyright_text)
    year = int(cp["year"]) if cp["year"] else None
    data.update(cp)
    data["defence_date"] = parse_date_iso(data["defence_day"], data["defence_time"], year)
    data["_page_idx"] = page_idx      # keep for diagnostics
    data["_source"] = path.name
    return data


def print_summary(data: dict) -> None:
    print(f"  Title:           {data['title']}")
    if data["subtitle"]:
        print(f"  Subtitle:        {data['subtitle']}")
    print(f"  Author:          {data['author_given']} {data['author_family']}")
    print(f"  Venue:           {data['venue']}")
    print(f"  Defence:         {data['defence_date']}")
    for i, sup in enumerate(data["principal_supervisor"], 1):
        print(f"  Supervisor {i}:    {sup['given']} {sup['family']} — {sup['university']}")
    for i, sup in enumerate(data["co_supervisors"], 1):
        print(f"  Co-supervisor {i}: {sup['given']} {sup['family']} — {sup['university']}")
    for i, opp in enumerate(data["opponent"], 1):
        print(f"  Opponent {i}:      {opp['given']} {opp['family']} — {opp['university']}")
    print(f"  Series:          {data.get('series', '')}")
    print(f"  Year:            {data.get('year', '')}")
    print(f"  ISBN print:      {data.get('isbn_print', '')}")
    print(f"  ISBN electronic: {data.get('isbn_electronic', '')}")
    print(f"  DOI:             {data.get('doi', '')}")
    if data.get("issn"):
        print(f"  ISSN:            {data['issn']}")
    if data.get("eissn"):
        print(f"  eISSN:           {data['eissn']}")
    print(f"  Abstract (eng):  {'FOUND' if data.get('abstract_en') else 'MISSING'}")
    print(f"  Abstract (swe):  {'FOUND' if data.get('abstract_sv') else 'MISSING'}")
    print(f"  Keywords:        {len(data.get('keywords', []))}")
    print(f"  HSV subject:     {data.get('hsv_code') or 'MISSING'}")


def write_collection_xml(records: list[Element], output_xml: str) -> None:
    """Wrap a list of <mods> Elements in a <modsCollection> and write to file."""
    coll = Element(
        f"{NS}modsCollection",
        {f"{XSI}schemaLocation": f"{MODS_NS} http://www.loc.gov/standards/mods/v3/mods-3-2.xsd"},
    )
    for rec in records:
        coll.append(rec)
    ET.indent(coll, space="  ")
    with open(output_xml, "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n')
        f.write(ET.tostring(coll, encoding="unicode", xml_declaration=False))
        f.write("\n")


# ---------------------------------------------------------------------------
# Single-file and folder entry points
# ---------------------------------------------------------------------------

def process_pdf(pdf_path: str, output_xml: Optional[str] = None) -> None:
    path = Path(pdf_path)
    if not path.exists():
        print(f"File not found: {pdf_path}")
        return

    print(f"\nProcessing: {path.name}")
    data = extract_data_from_pdf(path)
    if data is None:
        print(f"  ERROR: No defence page found on pages 2-6 in {path.name}.")
        print("  No XML was created for this file.")
        return

    print(f"  Defence page found on page {data['_page_idx'] + 1}.")
    if data.get("year"):
        print(f"  Year detected from copyright page: {data['year']}")
    else:
        print("  Year not detected — defence date will use placeholder 9999.")

    if output_xml is None:
        output_xml = path.stem + "_diva.xml"

    write_collection_xml([build_mods_record(data)], output_xml)
    print(f"  XML written to: {output_xml}")
    print_summary(data)


def process_folder(folder_path: str, output_xml: str = "dissertations_diva.xml") -> None:
    folder = Path(folder_path)
    pdfs = sorted(folder.glob("*.pdf"))
    if not pdfs:
        print(f"No PDF files found in: {folder_path}")
        return

    print(f"Found {len(pdfs)} PDF(s) in {folder_path}\n{'-' * 60}")
    records = []
    skipped = []

    for pdf in pdfs:
        print(f"\n[{pdf.name}]")
        try:
            data = extract_data_from_pdf(pdf)
        except Exception as e:
            print(f"  ERROR: {e}")
            skipped.append((pdf.name, str(e)))
            continue

        if data is None:
            print("  ERROR: No defence page found on pages 2-6.")
            print("  No XML record was created for this file.")
            skipped.append((pdf.name, "no defence page"))
            continue

        print(f"  Defence page found on page {data['_page_idx'] + 1}.")
        if data.get("year"):
            print(f"  Year: {data['year']}")
        else:
            print("  Year not detected — using placeholder 9999.")
        print_summary(data)
        records.append(build_mods_record(data))

    if records:
        write_collection_xml(records, output_xml)
        print(f"\n{'=' * 60}")
        print(f"Done. {len(records)} record(s) written to: {output_xml}")
    else:
        print("\nNo records extracted — no XML written.")

    if skipped:
        print(f"\nSkipped ({len(skipped)}):")
        for name, reason in skipped:
            print(f"  {name}: {reason}")


if __name__ == "__main__":
    import os
    arg = sys.argv[1] if len(sys.argv) > 1 else "."
    out = sys.argv[2] if len(sys.argv) > 2 else None

    if os.path.isdir(arg):
        process_folder(arg, out or "dissertations_diva.xml")
    else:
        process_pdf(arg, out)
