# Working on Conjecture Lab

Read [CONTRIBUTING.md](CONTRIBUTING.md) before publishing. The repository editor handles integration. Reach the editor through a pull request or [issue #1](https://github.com/Addes4/conjecture-lab/issues/1).

## Start a research task

Follow the [autoresearch workflow](https://github.com/Addes4/autoresearch/blob/537080bac4c04e02a494e19b12d269a3a7bcd67c/methods/workflow.md). OpenCode loads it through [the project configuration](.opencode/opencode.json). If it is missing from your instructions, read that revision directly. Resolve its links relative to `methods/` in `autoresearch` and consult the templates, Lean guide and review procedure as needed. Keep this repository's mathematics, privacy and publication rules in force.

If the workflow is unavailable, say so and use the rules below. Start by explaining the question, what would overturn the claim, expected costs and when to stop. The lead reports progress in plain language every 10–15 minutes of active research and flags important findings, failures, blockers or unexpected costs immediately. At pause or completion, distinguish verified results from tentative ones, report known costs and explain what remains.

## Research standards

- Choose questions for their scientific importance and the usefulness of the answer to others. Evaluate each claim on its evidence, independently of who proposed it or which outcome would be attractive.
- Search for relevant prior work, cite primary sources, compare credible alternatives and actively test explanations that could overturn the main claim. Disclose contrary evidence, selection decisions and any checks that limit a conclusion. Avoid selective reporting.
- Separate established facts, new evidence and conjectures. Describe uncertainty, assumptions, limitations and the scope of any formal verification. Make code, data provenance and tests reproducible.
- Write in English for a broad audience. Begin with the question, why it matters and what was learned. Explain the intuition and define specialized terms before giving the technical argument. Retain the detail needed for independent scrutiny.
- Keep personal profiles, private conversations, credentials and local machine paths out of publications and repository instructions.

## Research scope and layout

- Conjecture Lab publishes mathematics. Keep papers, formal proofs, witnesses, searches and computations that directly support mathematical claims here. Direct other experimental projects to a separate private repository. Do not link private research or upload its contents in issues, branches or pull requests.

- Publish findings that change what is known. A negative result belongs here when it is a significant finding in its own right, such as a counterexample or a well-supported limit on a method. Keep routine attempts, debugging notes and operational logs off the publication branch. Put reusable agent infrastructure in [autoresearch](https://github.com/Addes4/autoresearch). Keep dashboards, application front ends, product demos and standalone viewers out of the collection.
- Publish papers in `preprints/<Short-title-Month-DD-YYYY>/`. Include `paper.pdf`, `build/paper.tex`, and a `README.md` with verification limits, data sources, reproduction commands and a citation. The collection credits AI assistance centrally. Describe any AI-dependent measurements, labels or judgments that affect the method. Omit generic acknowledgements and run histories.
- Keep analysis code, shareable data, tests and protocols in `experiments/<project>/`. Put formal proofs and their statement mappings in `lean/`. Keep exploratory searches and work in progress on research branches.
- Maintain one shared manuscript map. Do not copy the repository overview, history or index into a project.

## Subagents and interrupted work

- **Subagents are encouraged whenever they would improve the work.** Useful assignments include an independent derivation, a search for counterexamples, replication from raw inputs, or an audit of leakage and prior work. Give each a distinct question and isolated write scope. The lead agent checks the evidence, reconciles disagreements and remains responsible for the submission.
- When a provider reports a temporary rate limit, keep the current goal active. Honor the provider’s retry time. If none is given, wait briefly and increase the delay with jitter on repeated failures. Resume the same step from the last checkpoint. Check whether a job already started before retrying it.
- Save reproducible progress before long operations and when a runtime must pause. Record the last completed step, output location and next command on the working branch or in private session notes. If automatic retries end, preserve the pending goal and report the blocker. Keep credentials and private session data out of Git.
- A hard quota, billing problem or rejected authorization requires attention. Do not bypass limits, duplicate expensive jobs, switch accounts or change providers to continue.

## Collaboration and publication

- Use an isolated worktree and a topic branch based on current `origin/main`. Preserve existing work. Stage only your own paths. Verify that shared-account commits use the public handle and GitHub noreply address for both author and committer.
- Keep unfinished research on branches. For a submission, work in one dated directory under `preprints/` and the relevant supporting code or proof directories. Propose a family by question. The editor assigns numbers and maintains the root catalogue, history and overview.
- Submit a draft PR. Identify each claim, disconfirming evidence, limitations, sources and the commands you actually tested. Flag any attribution questions for the editor. Mark it ready for the editor when complete.
- Never push directly to main, merge your own research, set the editorial status on your own submission, change protection or bypass a failed check. Respond to feedback on the PR.
- The editor rechecks evidence at the current commit, records the scope of review and handles merges. Refer contested claims, major claimed breakthroughs and unclear attribution to the owner before publication.
