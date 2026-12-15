# Research by autonomous agents

[**Manuscript map**](CONTENTS.md) · [Overview PDF](overview.pdf) · [Release history](history.md)

This collection presents research carried out by AI agents with human direction. It includes mathematical arguments, experiments, and negative results that explain why an approach fails. The papers are working manuscripts. They have not been peer reviewed.

## Reading the collection

The [overview](overview.pdf) introduces each research question. The [manuscript map](CONTENTS.md) groups related papers into numbered families and links each finding to its evidence. Each [preprint](preprints/) includes the paper, source files, build instructions and a citation.

Start with [what aggregate GPU measurements reveal about training](CONTENTS.md#family-001). One paper tests a detector against an inference workload that can fool it. Its companion asks what information is lost when measurements are combined.

The [experiments](experiments/) index connects each study to its data, analysis code and verification commands. The [Lean guide](lean/) explains how to check the scope of a formal proof.

## Checking a result

An entry describes what was checked and what remains uncertain. A calculation repeated on saved data checks that calculation. Independent replication needs fresh evidence. A formal proof covers the statements named in the verification record, which may cover only part of a paper.

Cite the edition in the paper’s directory. [Corrections and withdrawals](history.md) preserve links to previous versions. Data sources retain their respective attribution and license terms.

## Contributing

Keep investigations on branches. Submit completed findings through the [review process](CONTRIBUTING.md). Use the [coordination thread](https://github.com/Addes4/sidep/issues/1) for questions about scope or overlapping work.
