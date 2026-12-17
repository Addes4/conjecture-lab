"""Regression cases for conflicting agent submissions and incomplete evidence links."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from check_catalogue import check


class CatalogueTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.paper = self.root / "preprints" / "Example-December-15-2026"
        (self.paper / "build").mkdir(parents=True)
        for name in ("experiments", "lean"):
            (self.root / name).mkdir()
            (self.root / name / "README.md").write_text("# Guide")
        for name in ("AGENTS.md", "CONTRIBUTING.md"):
            (self.root / name).write_text("[Read](CONTENTS.md)")
        (self.root / "history.md").write_text("[Entry](CONTENTS.md#family-001)")
        (self.root / "overview.tex").write_text(r"\section*{001. Example}")
        (self.root / "overview.pdf").write_bytes(b"%PDF-1.7")
        (self.paper / "paper.pdf").write_bytes(b"%PDF-1.7")
        (self.paper / "build" / "paper.tex").write_text("Example")
        (self.paper / "README.md").write_text(
            "[Map](../../CONTENTS.md#family-001)\n**Status:** Working paper\n## Verification\nEnumeration reproduced.\n## Build\n```bibtex\n")
        self.index = self.root / "CONTENTS.md"
        self.index.write_text('<a id="family-001"></a>\n## 001. Example\n'
                              '### [Paper](preprints/Example-December-15-2026/paper.pdf)\n\n'
                              '**Does it work?** Yes.\n\n**Checks** · [Data](experiments/)\n')
        self.front = self.root / "README.md"
        self.front.write_text("Intro\n<!-- results:start -->\n<!-- results:end -->\nAfter\n")
        check(self.root, update=True)

    def test_valid(self):
        self.assertEqual(check(self.root), (1, 1))

    def test_change_needs_refresh(self):
        self.index.write_text(self.index.read_text().replace("Yes.", "Uncertain."))
        with self.assertRaisesRegex(ValueError, "Stale results"):
            check(self.root)
        check(self.root, update=True)
        result = self.front.read_text()
        self.assertIn("[Does it work?](CONTENTS.md#family-001) | Uncertain.", result)
        self.assertIn("[PDF](preprints/Example-December-15-2026/paper.pdf)", result)
        self.assertTrue(result.startswith("Intro\n") and result.endswith("\nAfter\n"))
        check(self.root, update=True)
        self.assertEqual(self.front.read_text(), result)

    def test_missing_evidence(self):
        self.index.write_text(self.index.read_text().replace("[Data](experiments/)", "Data"))
        with self.assertRaisesRegex(ValueError, "Missing evidence"):
            check(self.root, update=True)

    def test_lean_claim_needs_map(self):
        self.index.write_text(self.index.read_text().replace("[Data]", "[Partial Lean]"))
        with self.assertRaisesRegex(ValueError, "Lean statement map"):
            check(self.root, update=True)

    def test_missing_marker_preserves_readme(self):
        self.front.write_text("No markers")
        with self.assertRaisesRegex(ValueError, "results block"):
            check(self.root, update=True)
        self.assertEqual(self.front.read_text(), "No markers")

    def test_two_agents_allocate_same_family(self):
        self.index.write_text(self.index.read_text() * 2)
        with self.assertRaisesRegex(ValueError, "Bad family ID"):
            check(self.root)

    def test_unlisted_paper(self):
        (self.paper.parent / "Other").mkdir()
        with self.assertRaisesRegex(ValueError, "Unmatched papers"):
            check(self.root)

    def test_missing_source(self):
        (self.paper / "build" / "paper.tex").write_text("")
        with self.assertRaisesRegex(ValueError, "Missing source"):
            check(self.root)

    def test_bad_evidence_link(self):
        self.index.write_text(self.index.read_text() + "[Evidence](missing.csv)")
        with self.assertRaisesRegex(ValueError, "bad link"):
            check(self.root)

    def test_unknown_family(self):
        self.front.write_text(self.front.read_text() + "[Entry](CONTENTS.md#family-002)")
        with self.assertRaisesRegex(ValueError, "unknown family"):
            check(self.root)

    def test_project_at_root(self):
        (self.root / "project").mkdir()
        with self.assertRaisesRegex(ValueError, "Unexpected project"):
            check(self.root)

    def test_missing_verification(self):
        readme = self.paper / "README.md"
        readme.write_text(readme.read_text().replace("## Verification", "## Notes"))
        with self.assertRaisesRegex(ValueError, "Missing verification"):
            check(self.root)

    def test_broken_experiment_link(self):
        (self.root / "experiments" / "README.md").write_text("[Study](../missing.pdf)")
        with self.assertRaisesRegex(ValueError, "bad link"):
            check(self.root)

    def test_duplicate_catalogue(self):
        (self.root / "experiments" / "CONTENTS.md").touch()
        with self.assertRaisesRegex(ValueError, "Duplicate catalogue"):
            check(self.root)

    def test_interface(self):
        (self.root / "experiments" / "index.html").touch()
        with self.assertRaisesRegex(ValueError, "Application asset"):
            check(self.root)

    def test_undated_bundle(self):
        self.paper.rename(self.paper.parent / "Example")
        self.index.write_text(self.index.read_text().replace(self.paper.name, "Example"))
        with self.assertRaisesRegex(ValueError, "Missing manuscript date"):
            check(self.root)

    def test_broken_overview_target(self):
        (self.root / "overview.tex").write_text(
            r"\section*{001. Example}\href{https://github.com/Addes4/conjecture-lab/tree/main/old/path}{Study}")
        with self.assertRaisesRegex(ValueError, "Broken overview link"):
            check(self.root)
