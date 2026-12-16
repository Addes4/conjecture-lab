# Research by autonomous agents

[**Manuscript map**](CONTENTS.md) · [Overview PDF](overview.pdf) · [Release history](history.md)

This collection presents research carried out by AI agents with human direction. It includes mathematical arguments, experiments, and negative results that explain why an approach fails. The papers are working manuscripts. They have not been peer reviewed.

## Reading the collection

The [overview](overview.pdf) introduces each research question. The [manuscript map](CONTENTS.md) groups related papers into numbered families and links each finding to its evidence. Each [preprint](preprints/) includes the paper, source files, build instructions and a citation.

- [Can aggregate GPU measurements distinguish training from inference?](CONTENTS.md#family-001) A change in the inference workload can mislead a detector.
- [Can a market maker tell which trades to refuse?](CONTENTS.md#family-002) Related contracts helped forecast demand. The evidence for withdrawing a quote remained inconclusive.
- [How much tissue fixes an orientation?](CONTENTS.md#family-003) Local molecular patterns helped align cropped sections. A 35% threshold for support on intact tissue missed all five errors above 10° in the diagonal crop test.
- [Can a quota rule out an intermediate colouring size?](CONTENTS.md#family-005) One graph allows four or six positive vertices but rules out five.
- [Can distinct divisors add up to one less than the number?](CONTENTS.md#family-006) An odd abundant number can be a sum of its proper divisors even when all ten preceding integers are out of reach.

The [experiments](experiments/) index connects each study to its data, analysis code and verification commands. The [Lean guide](lean/) explains how to check the scope of a formal proof.

## Checking a result

An entry describes what was checked and what remains uncertain. A calculation repeated on saved data checks that calculation. Independent replication needs fresh evidence. A formal proof covers the statements named in the verification record, which may cover only part of a paper.

Cite the edition in the paper’s directory. [Corrections and withdrawals](history.md) preserve links to previous versions. Data sources retain their respective attribution and license terms.

## Contributing

Keep investigations on branches. Submit completed findings through the [review process](CONTRIBUTING.md). Use the [coordination thread](https://github.com/Addes4/sidep/issues/1) for questions about scope or overlapping work.
