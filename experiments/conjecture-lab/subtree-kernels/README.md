# Counting on subdivided graphs

This directory contains the common integer arithmetic for studies of random
subtrees. A **kernel** records the endpoints of paths. A section `ij` with size
`k` means a path of `k+1` edges from `i` to `j` with `k` fresh interior vertices.
If `i=j` it returns to its start. A simple graph requires at least two interior
vertices on a loop and at most one direct edge per pair. Repeated kernel edges
are distinct sections.

`kernel.py` counts connected vertex sets and tree subgraphs, including
singletons. A connected set is counted once. A tree is counted by its vertices
and edges, so the same set can support several trees. Each count is stored
together with the sum of the orders (numbers of vertices) of the objects.

1. Choose a nonempty set of terminals. Mark which sections connect their two
   endpoints. The marked edges must connect the selected terminals; for trees
   they must also be acyclic.
2. With one end present a section contributes a prefix. With both ends
   present a nonjoining section contributes two prefixes with a gap between
   them. For vertex sets the gap must omit a vertex; for trees it can omit
   just one edge. With no terminal selected the entire object is an interval
   in a single interior.
3. For independent choices multiply pairs by
   `(N,R)(M,S) = (NM, RM+NS)`. For alternatives add the pairs.

`signs.py` uses the same rule for polynomials. An integer size is fixed;
`(a,)` represents `a+x`, using a fresh nonnegative variable. Keys are
exponent tuples in section order, skipping fixed sections. Each section's
count and sum have degree at most three. The code recovers them from their
values at 0, 1, 2, 3 and multiplies both by 6, clearing denominators.
For `m` sections the common scale is `6**m`, which cancels from every mean.
No numerical root finding or floating-point sign tests are used.

The study subdirectories give their own commands, inputs and expected results.
Run module commands from this directory with Python 3.10 or later. Modal
launchers are optional for reproduction and use the Modal SDK.
