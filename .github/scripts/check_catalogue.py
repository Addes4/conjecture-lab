"""Check the publication index, manuscript packages and their local links offline."""

import re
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


def check(root):
    root = root.resolve()
    contents = (root / "CONTENTS.md").read_text()
    overview = (root / "overview.tex").read_text()
    history = (root / "history.md").read_text()
    check_pdf(root / "overview.pdf")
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
        check_pdf(path)
        source = path.parent / "build" / "paper.tex"
        require(source.is_file() and source.stat().st_size, f"Missing source for {entry}")
        readme = path.parent / "README.md"
        text = readme.read_text()
        for marker in (f"../../CONTENTS.md#family-{number}", "**Status:**", "## Build", "```bibtex"):
            require(marker in text, f"{readme} missing {marker}")
        docs.append(readme)
    for doc in docs:
        check_links(root, doc, families)
    return len(families), len(papers)


if __name__ == "__main__":
    families, papers = check(ROOT)
    print(f"Checked {families} result families and {papers} manuscript packages.")
