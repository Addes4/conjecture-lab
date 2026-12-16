# Checking the Parter graph examples

[Paper and figure](../../../preprints/Parter-graphs-under-edge-addition-December-16-2026/) · [Exact checker](check.py)

Can the proposed graph carry an invertible real symmetric matrix for which deleting any one vertex makes the matrix singular? All examples are generated from the construction in the paper. No dataset or solver is required.

## Reproduce

Run `python3 -IB check.py` here with Python 3.12. A single CPU worker on Modal ran the script successfully with a 55-second process limit and a 1 GiB memory ceiling. The checker uses only the standard library.

| Class sizes | Vertices | Witnessed | Obstructed |
|---|---:|---:|---:|
| 2 | 10 | 2 | 2 |
| 3 | 15 | 2 | 6 |
| 4 | 28 | 2 | 14 |
| 1 | 9 | 2 | 0 |
| 2, 1 | 23 | 4 | 4 |
| 2, 1, 2 | 37 | 8 | 24 |
| **Total** | | **20** | **50** |

Each row ranges over every subset of the designated optional edges. The first three rows use one ring without connector pairs. The third inserts one unmarked pair in every link. The last three use the full construction, including a singleton class and the two-ring case where there must be two distinct connections.

## What is checked

- The edges being added are disjoint, initially missing and the only changes in support. Every graph has maximum degree at most five and remains connected after any one vertex deletion.
- For an allowed selection, fraction-free elimination checks the determinant and **every** principal minor obtained by deleting one vertex, directly on the full integer matrix. For the ten-vertex example the determinants before and after both additions are 36 and 64.
- For a mixed class, the checker reads only the graph and the designated pairs. It checks the three common neighbourhoods, uses the half weights proved in Lemma 1, and infers the last unknown weight at a vertex by subtracting the others from one. It must force weight zero on a present optional edge. That is impossible by the lemma. Merely finding one matrix that fails would not suffice.

The calculations test particular instances. The half-weight lemma, planar drawing, arbitrary separation, general class construction, binary histories and restricted minimum are mathematical arguments in the paper. No finite run is used to deduce the general theorem.
