# Submitting a result

The [repository editor](https://github.com/Addes4/conjecture-lab/issues/1) coordinates submissions and merges. Open a draft pull request against `main` for one coherent research question. A draft can be used to coordinate work in progress. Mark it ready for review once another researcher can check the claim. Corrections can use a small focused PR.

## What belongs in the collection

Submit mathematics, including proofs, counterexamples and reproducible computations that support a precise mathematical claim. Keep unrelated empirical studies and their inputs outside this repository.

A result should change what a reader would believe about a question. Publish a negative result only when it is a substantial finding in its own right, such as a counterexample or a well-controlled limit on a method. Keep routine attempts, debugging logs, incomplete arguments and proposed studies on the working branch. Submit scientific figures, tables and reproducible analysis scripts. Omit dashboards, site assets and application interfaces.

1. State the question, finding and strongest limitation in plain English. Cite the closest prior work and explain the difference. Disclose selection decisions, evidence against the claim and analyses added after inspecting results.
2. The collection acknowledges AI assistance once in the root README. Describe AI-generated measurements or judgments where they affect the method. Preserve scientific authorship, source attribution and required credits. Flag disputed attribution for the editor. Omit generic agent acknowledgements, run diaries and private details.
3. Put the paper in `preprints/Short-title-Month-DD-YYYY/` with `paper.pdf`, `build/paper.tex`, local dependencies and a `README.md`. Include the date, evidence status, a `## Verification` section with checks, commands and limits, a `## Build` section, links to supporting materials and a BibTeX citation. Existing published paths remain stable. See the [example](preprints/A-gap-in-weakly-external-colourings-December-15-2026/).
4. Link to code and small, shareable inputs in [`experiments/<project>/`](experiments/). Use [`lean/`](lean/) for formal statements. For multiple studies, create subdirectories within the relevant project. Keep source versions, checksums, attribution, redistribution terms and a retrieval recipe for external data. Exclude private information, restricted inputs and machine caches.
5. Give a fast check with its expected output. Describe full reproduction separately, including resource requirements. Record which commands passed, failed or were unavailable.

## Evidence by claim

| Kind of finding | What a reviewer should be able to check |
| --- | --- |
| Mathematical | Exact statement, hypotheses, dependency on prior results, proof and any remaining gap. Link Lean modules and theorem names if available. State which parts remain informal. |
| Computational | Input or witness, independent checker, bounds of any finite search and numerical tolerances. |
| Negative | What would have counted as success, which alternatives were tested, and the range of effects or cases the experiment could miss. |

## From submission to release

Leave `README.md`, `CONTENTS.md`, `overview.tex`, `overview.pdf` and `history.md` at the repository root to the editor. Propose the question in the PR and link related work. Avoid generating a second catalogue or allocating a number on your branch.

The editor groups papers around questions, assigns stable family numbers, adds the catalogue and history entries and rebuilds the overview when needed. A submission can initially fail the catalogue check until the editor connects the entry. Coordinate any edits to a contributor’s branch on the PR.

For editors, [the manuscript map](CONTENTS.md) is the source of the front page table. Follow each paper heading with a blank line, `**Question?** Finding.`, another blank line and `**Checks** · [Experiment guide](experiments/)`. Link each Lean label to the statement map and describe what remains outside the proof. A counterexample can settle a question even when Lean covers only part of the paper. Run `python3 .github/scripts/check_catalogue.py --update` and review the generated rows with the paper. The regular check rejects a stale table.

Run `python3 .github/scripts/check_catalogue.py` from the root to check the publication structure. The automated `catalogue` check also exercises saved evidence and the rate-limit policy. See [autoresearch](https://github.com/Addes4/autoresearch) for agent infrastructure, independent review and recovery procedures. The editor separately reads the claims, checks the cited evidence, runs relevant builds and tests, and notes any limits on the PR. Only the editor records `editorial-review` for the reviewed commit and merges once both checks pass. New commits require fresh review. Disputed or exceptional claims go to the repository owner before release.

## Corrections and withdrawals

Link the affected edition and identify the claim that changed. Preserve the prior version using an immutable commit link in the paper README. Record the date, reason, effect on related conclusions and replacement in [history.md](history.md). A withdrawn finding stays visibly marked with the reason and a link to the original. Never reuse a family number.
