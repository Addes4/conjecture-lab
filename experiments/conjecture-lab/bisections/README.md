# Reproducing the vertex-set quota search

[Paper](../../../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [Lean mapping](../../../lean/odd-quotas/README.md)

## Small independent check

From this directory, using Python 3.10 or later and a C++20 compiler:

```sh
python3 -B verify.py
c++ -std=c++20 -Wall -Wextra -Wpedantic -O3 census.cpp -o census
python3 -B verify.py --graph6 | ./census 13
```

`verify.py` builds the actual edges and checks signed neighbourhood sums for all colourings. The independent C++ implementation uses precomputed local masks and sets of attainable quotas. The thirteen-vertex input has graph6 code `L?r@xgxoE?E?K?`. The C++ output is `region=511` and `total=1 screened=1 failures=1`. Bit zero represents vertex zero, so mask 511 is vertices 0–8.

| Positives | Legal | Legal with at most 4 positives in 0–8 |
|---:|---:|---:|
| 4 | 1 | 1 |
| 5 | 11 | 0 |
| 6 | 120 | 57 |
| 7 | 120 | 63 |
| 8 | 11 | 11 |
| 9 | 1 | 0 |

## Complete census

The generator is [nauty 2.9.3](https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz), archive SHA-256 `9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b`. Build `geng` with `./configure` followed by `make -j2 geng` in the extracted directory. It is not vendored. Use a `geng` from that build on PATH. Inputs are ordinary graph6 without a header. Include disconnected graphs: no `-c` flag.

```sh
geng -D5 9 | ./census 9
geng -D5 11 | ./census 11
geng -D5 12 | ./census 12
geng -D5 -u 12
```

Use orders 1 through 12 for the full table. The last command generates the independent **unsplit count only**. One through eleven can be run locally on a single CPU. Twelve is much larger; choose either the local pipe or the parallel computation below. The study used local generation through order eleven, separate McKay files, and the distributed order-twelve scan. It did not repeat the entire order-twelve colouring check on a second implementation.

| Order | Graphs of maximum degree at most 5 | Failing graphs |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 2 | 0 |
| 3 | 4 | 0 |
| 4 | 11 | 0 |
| 5 | 34 | 0 |
| 6 | 156 | 0 |
| 7 | 888 | 0 |
| 8 | 7,459 | 0 |
| 9 | 84,245 | 0 |
| 10 | 1,249,973 | 0 |
| 11 | 22,849,510 | 0 |
| 12 | 495,369,040 | 0 |

At orders 9 and 10, we also used Brendan McKay's [Combinatorial Data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) (CC BY 4.0, accessed December 15, 2026). The data are not redistributed. Download `graph9.g6` and `graph10.g6.gz` from that page. SHA-256 of each **uncompressed** file:

- `graph9.g6`: `839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123`
- `graph10.g6`: `923cabf28082cba3ee296251d23eee21b32056b36cf4952e42958d468357df36`

```sh
./census 9 --control < graph9.g6
./census 10 < graph10.g6
```

The order-nine control includes budgets **below** the eligibility threshold. It detects 137 failing graphs among 84,245 eligible graphs in the 274,668-line file. This counts each graph at most once, unlike the paper's count of failing quota instances. The order-ten file has 12,005,168 lines; the checker drops degrees above five.

## Distributed replication

The tested runner used Modal CLI 1.6.0, up to 24 one-core workers, 512 MiB per worker, and a separate invocation per `geng` residue class. It builds the generator from the hashed archive. Only the checker source and the runner are required.

```sh
modal run --quiet --write-result check9.json census_modal.py --order 9 --classes 4
modal run --quiet --write-result check12.json census_modal.py --order 12 --classes 192
```

The nine-vertex control reproduced 84,245 graphs and no eligible failures. The order-twelve results are saved in [order12.json](order12.json), SHA-256 `081f97b447c039df2905b8a3512ed23ae677bae6cdfb3cc42aaf41426f179286`.
The runner compares the input and screened counts against `geng` for each shard. The 192 distinct residues sum to 495,369,040, matching a local unsplit count. No claim of a formal proof of enumeration completeness is made.

## How the checker works

For each vertex and possible neighbourhood, build a bitset of colourings at which that vertex passes. Intersect the bitsets for the actual graph. For each remaining colouring, mark the odd regions where that colouring uses at most half the region, rounded down. Reversing all signs complements this last mask exactly for odd regions. Scan positive-class sizes in ascending order, tracking whether a previously attainable size has been followed by a skipped size and then another attainable size for the same region.

The unrestricted spectrum is symmetric under sign reversal. If a central size exists, each odd-region spectrum contains a central size. Its union with its reflection is the unrestricted spectrum. Thus any unrestricted gap either fails the explicit central check or forces a gap in an odd-region spectrum. The [Lean reduction](../../../lean/odd-quotas/Quota.lean) then rules out any missed eligible quota. This explains the algorithm; the C++ implementation itself is not formalized.
