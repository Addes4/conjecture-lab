# Is thirteen the first possible order?

`Quota/Minimum.lean` proves `Sidep.Quota.Minimum.through_twelve` for every
finite vertex type of cardinality at most twelve. `minimum_order` combines
that lower bound with the thirteen-vertex witness in `Quota.lean`.

The proof covers disconnected graphs and isolates. It does not require a
graph generator, a census of unlabelled graphs, or an existing theorem on
unrestricted class sizes. It does not verify the separate census totals.

The 34 size pairs in `complete` include every split with `a+b ≤ 12` and
`a ≥ b+3`, even when `b = 0`. For `a = b+2` only `b = 2,3,4,5` can occur
in the extremal obstruction: the larger side must see at least two vertices
on the other side. For class sizes differing by zero or one there is no
inward step to prove.

For scale, the generated sources contain 33,985 crossing-matrix leaves,
20,992 improving permutations and 194,746 move instructions. These are
descriptive counts of the hints. No theorem assumes a particular count.

## Replay

Run from `lean/odd-quotas` with `Quota.Subcubic` and its imports already
built. The files `Case*.lean` contain the certificates, so neither the
search nor a C++ compiler is needed to check the proof.

```sh
LEAN_NUM_THREADS=1 lake env python3 Quota/Minimum/check.py
```

This rechecks every minimum-order source in dependency order, one Lean
process at a time, with `-j1 -M 2300`. It writes compiled objects under
`.lake/build/lib/lean`. Use `--list` to see the order. With those objects
already checked, `lake env lean Quota/Minimum.lean` checks the final
assembly and reports the axioms of the two main theorems.

## How the certificate works

1. `Extremal.lean` reduces an interval gap to an inward step, using the
   odd-region reduction for the starting endpoint. For the central step
   take a maximum bisection. If it is illegal, moving a bad vertex gains
   at least two cut edges. In an optimal split one step off balance
   every vertex on the larger side then has at least two more crossing
   than internal edges. No legality assumption is made on the other side.
2. Label the larger class first (size `a`), then the smaller (size `b`).
   The crossing matrix has `b` rows of `a` bits. `Labels.lean` chooses a
   maximum labeling, comparing rows by weight then bits, in row order.
   `Normal.lean` proves that this labeling passes the row restrictions
   and that no permutation can improve one of its prefixes.
   `Prefix.lean` and `Coverage.lean` verify that the tree covers that
   labeling. Every omitted prefix needs either a proved row restriction
   or explicit permutations giving a strict improvement.
3. `Words.lean`, `WordFacts.lean` and `Masks.lean` give the bit-level
   semantics of the truth tables. Each bit of a region table represents
   one marked set. Each bit of an internal-neighbour table represents one
   possible row. `Layout.lean` shows that an actual graph supplies a
   symmetric choice of rows admitted by the initial tables.
4. `Verify.lean` and `Replay.lean` handle all remaining choices together.
   A move proposes a new smaller class of size `b+1`. For an odd region
   the old and new smaller classes must agree on whether they are a
   strict minority there. This handles either sign. For bisections there
   is only one obligation; either orientation of the result is available.
   If some vertex can reject a move, the checker must also cover the
   rows that reject it, after propagating forced reciprocal edges.
   `Realize.lean` decodes a successful move into a legal graph colouring.

Each leaf stores 72-bit instructions, least significant first, at
one-based addresses. The low 12 bits give the proposed class, the next
12 the continuation, then three 16-bit fields each give a vertex (low
four bits) and a child address. Address zero succeeds only for exhausted
region obligations or inconsistent domains. Fuel rules out cycles.
`Seal` permits separate kernel checks of pieces and reassembles them by
exact unions and single-row extensions.

The matrix is read in fields of `a` bits, starting with row zero at the
least significant end. A nonzero skip encodes the first improved row in
the low four bits, the row permutation in three-bit fields starting at bit
four, and the column permutation in four-bit fields starting at bit twenty.
Column numbers increase from the least significant bit within each row.

## Regenerating hints

```sh
python3 Quota/Minimum/generate.py
```

The untrusted C++17 search and Python encoder make no decisions that
the proof needs to accept on trust. The generator also supports
`--only A B`, where `A` and `B` are the two class sizes. It compiles a
temporary executable, generates deterministic integer hints and writes
only changed case sources. Replay the resulting sources after regeneration.
