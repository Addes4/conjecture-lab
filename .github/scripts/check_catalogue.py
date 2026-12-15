"""Check the publication index, manuscript packages and their local links offline."""

import re
from datetime import datetime
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
FAMILY = re.compile(r'<a id="family-(\d{3,})"></a>\s+## (\d{3,})\. ', re.M)
PAPER = re.compile(r'^### \[.+?\]\((preprints/[^/]+/paper\.pdf)\)', re.M)
LINK = re.compile(r'\]\(([^)\s]+)\)')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_pdf(path):
    with path.open("rb") as stream:
        require(stream.read(5) == b"%PDF-", f"Invalid PDF header in {path}")


def check_links(root, doc, families):
    for url in LINK.findall(doc.read_text()):
        target = urlsplit(url)
        if target.scheme or target.netloc:
            continue
        path = (doc.parent / unquote(target.path)).resolve() if target.path else doc
        require(path.is_relative_to(root) and path.exists(), f"{doc.name}: bad link {url}")
        if path == root / "CONTENTS.md" and target.fragment.startswith("family-"):
            require(target.fragment[7:] in families, f"{doc.name}: unknown family in {url}")


def check_layout(root):
    """Check the paths used on a clean publication checkout."""
    for child in root.iterdir():
        if child.name.startswith(".") or not child.is_dir():
            continue
        require(child.name in {"preprints", "experiments", "lean"},
                f"Unexpected project at repository root: {child.name}")
    for directory in ("experiments", "lean"):
        require((root / directory / "README.md").is_file(), f"Missing {directory} guide")
    for folder in (root / "experiments", root / "preprints", root / "lean"):
        for path in folder.rglob("*"):
            rel = path.relative_to(root)
            if any(part.startswith(".") or part in {"__pycache__", "node_modules", "runs", "cache"}
                   for part in rel.parts):
                continue
            if path.name in {"CONTENTS.md", "overview.tex", "overview.pdf", "history.md"}:
                raise ValueError(f"Duplicate catalogue file: {rel}")
            if path.name in {"dashboard.py", "index.html", "viewer.mjs"} or path.suffix == ".css":
                raise ValueError(f"Application asset in publication: {rel}")
            if path.is_file() and path.suffix == ".md":
                yield path


def check_paper_name(directory):
    fields = directory.name.rsplit("-", 3)
    require(len(fields) == 4 and fields[0], f"Missing manuscript date in {directory.name}")
    try:
        datetime.strptime("-".join(fields[1:]), "%B-%d-%Y")
    except ValueError as exc:
        raise ValueError(f"Invalid manuscript date in {directory.name}") from exc


def check(root):
    root = root.resolve()
    supporting_docs = list(check_layout(root))
    contents = (root / "CONTENTS.md").read_text()
    overview = (root / "overview.tex").read_text()
    history = (root / "history.md").read_text()
    check_pdf(root / "overview.pdf")
    for target in re.findall(r"https://github.com/Addes4/sidep/(?:tree|blob)/main/([^}]+)", overview):
        require((root / target).exists(), f"Broken overview link: {target}")
    families = set()
    papers = {}
    headings = list(FAMILY.finditer(contents))
    require(headings and len(headings) == contents.count('id="family-'), "Bad family heading")
    for i, heading in enumerate(headings):
        number, title_number = heading.groups()
        require(number == title_number and number not in families, f"Bad family ID {number}")
        families.add(number)
        require(f"CONTENTS.md#family-{number}" in history, f"Missing history for {number}")
        require(r"\section*{" + number + "." in overview, f"Missing overview for {number}")
        end = headings[i + 1].start() if i + 1 < len(headings) else len(contents)
        entries = PAPER.findall(contents[heading.end():end])
        require(entries, f"No manuscripts in family {number}")
        for entry in entries:
            require(entry not in papers, f"Duplicate paper {entry}")
            papers[entry] = number

    released = {f"preprints/{p.name}/paper.pdf" for p in (root / "preprints").iterdir()
                if p.is_dir()}
    require(set(papers) == released, f"Unmatched papers: {set(papers) ^ released}")
    docs = [root / name for name in ("README.md", "CONTENTS.md", "history.md",
                                     "AGENTS.md", "CONTRIBUTING.md")]
    for entry, number in papers.items():
        path = root / entry
        check_paper_name(path.parent)
        check_pdf(path)
        source = path.parent / "build" / "paper.tex"
        require(source.is_file() and source.stat().st_size, f"Missing source for {entry}")
        readme = path.parent / "README.md"
        text = readme.read_text()
        for marker in (f"../../CONTENTS.md#family-{number}", "**Status:**", "## Build", "```bibtex"):
            require(marker in text, f"{readme} missing {marker}")
        provenance = re.search(r"^## Provenance(?: and verification)?[ \t]*$(.*?)(?=^## |\Z)", text, re.M | re.S)
        require(provenance and provenance[1].strip(), f"Missing provenance for {entry}")
    for doc in docs + supporting_docs:
        check_links(root, doc, families)
    return len(families), len(papers)


if __name__ == "__main__":
    families, papers = check(ROOT)
    print(f"Checked {families} result families and {papers} manuscript packages.")
