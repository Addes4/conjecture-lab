# Checking deletion signs

This checks the finite examples in [Deleting edges and mean subtree order](../../../preprints/Deleting-edges-and-mean-subtree-order-December-17-2026/). Run from the repository root with Python 3.10 or later, standard library only:

```sh
python3 -B experiments/conjecture-lab/subtree-deletion/verify.py
```

Expected output:

```text
t=64: bounds pass; 34359607296 of 35433349120 edges are in the clique
Delete None: 388057147388 trees, order sum 6233354298368
Delete (0, 1): 312154544861 trees, order sum 5016613424336
Delete (0, 2): 302299262533 trees, order sum 4855933523344
20 vertices: all 28 clique deletions raise the mean
```

**Small graph.** Vertices 0 through 7 form a clique. Each consecutive pair `(0,1)`, `(2,3)`, `(4,5)`, `(6,7)` gets three additional common neighbours of degree two, numbered in order from 8 through 19. Clique edges have two symmetry types. For the original graph and each deletion representative the checker sums matrix-tree cofactors of induced subgraphs. It groups interchangeable new neighbours by how many appear, with binomial multiplicity. Disconnected supports contribute zero, and singletons contribute one. The computation includes sets missing clique vertices. It does not use the conditional edge probabilities from the paper.

**Large graph.** The first line checks the two explicit bounds in the paper by exact integer fractions. The proof that the bounds suffice is mathematical. The edge counts are not the result of enumerating all deletions.

The checks use no downloads, external datasets or random seeds. The full run takes a few seconds on one CPU. No claim is made about the smallest example.
