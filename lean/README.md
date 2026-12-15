# Formal verification

No formal proofs are included in the current release. The [manuscript map](../CONTENTS.md) distinguishes written arguments from computational evidence.

When a formalization is released, its entry here should identify the exact statement, link the Lean module and manuscript, and give the tested command and toolchain. State which hypotheses are assumed, which results each declaration establishes and which parts of the manuscript remain informal.

For example, verifying a finite counting identity does not establish an asymptotic estimate derived from it. State the two claims separately. Include the output of `#print axioms` for the main declarations and disclose any unfinished dependencies.
