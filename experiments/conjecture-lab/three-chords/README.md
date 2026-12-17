# Counting on a cycle with three chords

See [the paper](../../../preprints/Three-chords-and-two-reversals-December-17-2026/) for the proofs. No packages, input files, downloads or random seeds are required. From the repository root, use Python 3.10 or later:

```sh
python3 -B experiments/conjecture-lab/three-chords/verify.py
python3 -B experiments/conjecture-lab/three-chords/check_arcs.py
python3 -B experiments/conjecture-lab/three-chords/check_small.py
```

The first check takes six interior lengths in cyclic order, with chords across sections 0, 2 and 4. It counts objects meeting no chord endpoint, a proper consecutive run of endpoints, or all six endpoints. Each row gives the graph order, then `(count, order sum)` for connected vertex sets and for tree subgraphs:

```text
1801 (1213540515342, 1657444497776341) (2645328180646, 3612866746739746)
5102 (48959971376256, 189853873988732906) (92201178532132, 357483736561704462)
5101 (24801022432502, 96334031774967476) (52983573979951, 205555206898873251)
Both comparisons and the contraction pass by exact arithmetic.
```

The second check uses intervals of the inner cycle, adding the three paths locally. It agrees on five cases. The two counts use the same graph specification and the same rule for completing a cycle, but partition the objects differently. The third check generates the actual graph and independently enumerates vertex and edge subsets, including singletons. Its three tiny test graphs give the following pairs of moments:

```text
(1, 0, 1, 0, 1, 0) ((149, 732), (711, 4938))
(1, 0, 2, 0, 1, 2) ((430, 2968), (2157, 19906))
(2, 0, 1, 1, 1, 0) ((328, 2047), (1615, 13695))
```

The large examples were selected after exploring arch lengths and spacing. Signs can change: at `(t,d,b) = (210,40,1)` the connected-set mean is still **below** the subtree mean; at `(215,40,1)` it is above. For the growing-girth family the choice `s = 4` reverses contraction alone. These are existence results, not claims of monotonicity or of a sharp threshold. All checks run on one CPU in seconds.
