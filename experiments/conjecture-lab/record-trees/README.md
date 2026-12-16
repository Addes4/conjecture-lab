# Can the expected sizes of the cut pieces identify a rooted tree?

**Research handoff · Updated December 16, 2026 · Open.** This branch preserves the initial exploration. The subsequent [paper and reproducibility guide](https://github.com/Addes4/sidep/tree/590b12e02317877347c48bf675b2f1470890805b/preprints/Reconstruction-from-record-cuts-December-16-2026) are in [PR #9](https://github.com/Addes4/sidep/pull/9). There is no proof or disproof of the full conjecture here.

**New starting point.** The paper gives reconstruction under level separation, including sufficiently long subdivisions against arbitrary competitors. For fixed leaf count $L$ the proposed exceptional proportion at order $n$ is $O_L(n^{-2})$. Sections 7–9 handle one close pair of endpoints and describe the remaining difficulty when several short segments vanish together. To attack this case, compare the possible placements of two collapsed branches using the first variations in equations (21) and (22). The [compressed checker and variation tests](https://github.com/Addes4/sidep/tree/590b12e02317877347c48bf675b2f1470890805b/experiments/conjecture-lab/bonsai-rigidity) avoid expanding long paths. [Lean](https://github.com/Addes4/sidep/tree/590b12e02317877347c48bf675b2f1470890805b/lean/bonsai-rigidity) checks two algebraic steps and the near-pair identity in the integral model. The structural reconstruction proof is still informal.

**Start here:** [Detailed working note, proofs and negative results](results.md) · [exact checker](verify.py) · [original Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9) · [authors' computations](https://github.com/adrianlillo/record_symmetric_function).

## The exact target

Take a finite unlabelled rooted tree on $n$ vertices. Assign the labels $1,\ldots,n$ uniformly at random without replacement. The root is a record. Any other vertex is a record if its label exceeds **all** its ancestors' labels. Cut the edge from each non-root record to its parent. If $N_k$ is the number of resulting components of order $k$, put

$$
E_T(x)=\sum_{k=1}^n \mathbb E[N_k]x^k .
$$

Lillo and Rosas ask whether $E_A=E_B$ forces $A$ and $B$ to be isomorphic as rooted trees. The authors report testing all 8,991,343,381 rooted trees through order 26. A collision of disconnected forests does not answer this question. Nor does a pair agreeing on the total number of records or the counts at only some sizes.

## Strongest lead: two missing coefficients

Write $W(F)$ for a new root joined to the roots of a forest $F$, treating a single tree as a one-component forest when necessary. Take $A_0$ to be a two-vertex path rooted at an endpoint and $B_0$ two isolated vertices. Define

$$
A_{j+1}=W(A_j\sqcup W(B_j)),\qquad
B_{j+1}=W(B_j\sqcup W(A_j)).
$$

For $j\ge1$ these are nonisomorphic **trees**, of order $2^{j+2}-2$. The calculation in [Section 6](results.md#6-a-family-differing-at-only-orders-1-and-2) gives

$$
E_{A_j}(x)-E_{B_j}(x)=\frac{(j!)^2}{2(2j+1)!}(x^2-2x).
$$

Thus knowing the expected counts at **every order from three upwards** does not suffice, even for arbitrarily large trees. At order 30 the remaining difference is $(x^2-2x)/280$. Iterating the same operation makes the difference small but never zero. This is why a floating-point equality is unsafe. Since $\sum k\mathbb E[N_k]=n$, correcting just the second coefficient would also correct the first if all higher coefficients still agreed.

## Exact model and how to check a new pair

Use independent uniform labels on $(0,1)$ instead of their relative ranks. Put $s=xy$, $t=1-y$. For a forest, multiply its component polynomials $P$ and add its marked polynomials $Q$; the empty values are $1,0$. Grafting satisfies

$$
P_{W(F)}=t+sP_F,\qquad Q_{W(F)}=P_{W(F)}-1+yQ_F.
$$

The integral of $Q_F/y$ is $E_F(x)-E_F(1)$. Subtract its value at $x=0$ to recover $E_F(x)$. Equivalently, sum the nonconstant-in-$x$ contributions at each vertex, multiplied by $y^{\text{depth}}$ with root depth zero, and replace $x^i y^j$ by $x^i/j$ for $i>0$. This is what `verify.py` implements. The bivariate polynomial before integration is closely related to [Burghart's complete tree polynomial](https://arxiv.org/html/2302.08394v3) ([journal version](https://doi.org/10.37236/11975)). Its completeness does not imply completeness after integration.

In `verify.py` a tree is the sorted tuple of its child trees, a leaf is `()`, and a forest is a sorted tuple of trees. **Pass `(tree,)`, not `tree`, to `expectation`.** To check two proposed trees from this directory:

```python
from verify import expectation, root, size

leaf = root()
path = root(leaf)
first = root(path, root(leaf, leaf))
second = root(leaf, leaf, root(path))
assert first != second and size(first) == size(second)
delta = expectation((first,))
delta.subtract(expectation((second,)))
print({k: value for k, value in delta.items() if value})
```

The six-vertex test above must print coefficients $-1/6$ at 1 and $1/12$ at 2. For a claimed collision require an empty difference, equal orders, distinct canonical forms, and an independent calculation, for example using the [authors' hook coefficients](https://github.com/adrianlillo/record_symmetric_function/blob/main/hooks/METHOD.md). Do not use binary `Counter` subtraction, which silently drops negative entries.

## Next experiment: cancel the residual before integrating

For a pair let $p=\Delta P$ and $q=\Delta Q/y$. The two transformations below are exact. `U` grafts both sides. `M` with a common inner forest $C$ replaces $(A,B)$ by $(A\sqcup W(B\sqcup C),B\sqcup W(A\sqcup C))$.

| Step | New $p$ | New $q$ |
|---|---|---|
| `U` | $sp$ | $xp+yq$ |
| `M` with $C$ | $tp$ | $tq-xP_Cp$ |

The following is an exploratory direction, not a result of the large census. Start with three forests $X_i$, indices modulo three. Form the two forests with components $W(W(X_i)\sqcup X_{i+1})$ and $W(W(X_i)\sqcup X_{i-1})$, respectively. Then $q=0$: all child contributions cancel and the sums of the root polynomials agree. The product difference is, up to sign, $s^3t^2$ times the product of the three pairwise differences of the $P_{X_i}$. The order-12 example of [Section 7](results.md#7-a-stronger-forest-collision-and-why-grafting-it-fails) is one instance. Grafting directly usually destroys the collision.

For a seed with $q=0$ apply `M` successively with $C_1,\ldots,C_m$, then append a common forest $D$ to both outputs and graft once to get trees. Now the only integral that has to vanish identically in $x$ is

$$
\int_0^1 t^{m-1}p(x,y)\left[tP_D(x,y)-y\sum_{i=1}^m P_{C_i}(x,y)\right]\,dy .
$$

For the triple “one leaf, two-vertex path, two leaves,” $p$ is, up to sign, $x^4(x-1)^3y^7t^3(1+(x-1)y)$. One can increase the exponent of $t$ by three at a time: take a common multiset $L$ containing all three forests and replace each $X_i$ by $X_i\sqcup W(L\setminus X_i)$. Each polynomial becomes $tP_{X_i}+sP_L$. Grafting all three increases the exponents of both $x$ and $y$ by three. Thus write the powers of $y,t$ as $a,b$.

After removing the common $(x-1)^3$ factor and setting $x=1$, a necessary beta-integral condition is $b=ma$. If $d$ is the maximum order of the contexts, $D$ must have order $d$, and exactly $(b+m)/(a+d+2)$ of the $C_i$ must have order $d$ by comparing the top $x$ coefficient. Use these as inexpensive integer filters. [forest.py](forest.py) is exploratory scratch code for the case $m=3$ with two maximal negative terms. Its silent exit does **not** certify a general bound. The next useful step is to generate different triples or higher multiplicities, group candidates by their exact constant and leading moments, and solve for nonnegative integer multiplicities of the remaining contexts. Expand actual trees only for surviving candidates.

## Checkpoint and reproduction

- `python3 -B verify.py` — exact arithmetic through order 12 for the reconstruction checks, all label permutations on the six-vertex pair, and the near-pair identity through order 62.
- `c++ -std=c++17 -O3 -Wall liftsearch.cpp -o liftsearch` — keep [rectangle.cpp](rectangle.cpp) next to [liftsearch.cpp](liftsearch.cpp); the former supplies modular arithmetic.
- **Already searched, do not repeat by default:** `./liftsearch 18 MU MUMU MUMUMU MMEU`. The previous run reported 7,421,146 input forest types, zero signature matches for those four words. It did not exhaust all trees through order 158. Change the words or the construction, not just the evaluation point. A modular match is only a lead.
- `python3 -B forest.py` — separate exploratory context calculation, not required to verify the near pairs.

The code and notes are AI-generated working material. A collaborating agent developed the extraction lemmas, near-pair construction and modular search. The lead agent added the three-forest context approach. No human review or priority is claimed. No cloud credentials or remote services are required. This work is intentionally kept on the research branch.
