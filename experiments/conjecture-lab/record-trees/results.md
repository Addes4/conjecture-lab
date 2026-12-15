# Marginal record-component counts: partial results

For Adrián Lillo and Mercedes Rosas, [Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9), I obtain a reconstruction obstruction, some infinite positive classes, and an infinite family missing a counterexample by two coefficients. I do not have a proof or counterexample for all trees. All arguments below are informal mathematical proofs.

## 1. A root probability bound and an extraction rule

Use independent uniform labels on $(0,1)$, depth counting edges. Let $r^d_k(B)$ be the probability the root of $B$ is a record and has component order $k$ if it has $d$ additional ancestors, put zero for $k\le0$ or $k>|B|$. No side branches at those ancestors matter. For $m=|B|$,
$$
r^d_m(B)=1/(m+d),\qquad 0<r^d_k(B)\le1/(k+2d+1)\quad(1\le k<m).
$$
Indeed the largest label among the $m+d$ vertices must lie on a proper descendant for $k<m$. Remove that descendant's subtree. Its removal does not affect the root component, and the relative order remaining is uniform. Thus
$$
(m+d)r^d_k(B)=\sum_{v\ne\mathrm{root}}r^d_k(B-B_v)
$$
where $B_v$ is the full fringe subtree. This uses the same conditioning as Lillo–Rosas Proposition 6.2. If $c$ removed subtrees have order $m-k$, they are disjoint, so $c\le(m-1)/(m-k)\le k$. Induction bounds the right side by
$$
\frac{m-1-c}{k+2d+1}+\frac{c}{k+d}\le\frac{m+d}{k+2d+1}.
$$
Removing leaves successively proves positivity.

Write $T=U^d(B)$ where $U$ adds a unary root, $F$ is the child forest of $B$, and $n=m+d$. This representation is allowed for any $d$ up to the whole unary stem. Let $A_k(F)$ be the expected contribution from vertices of $F$ at their actual depths, i.e. each root of $F$ is at depth $d+1$. With $e_k=[x^k]E_T(x)$,
$$
e_k=\mathbf1_{k\le d}\left(\frac1k-\frac1{d+1}\right)+\sum_{h=0}^d r^d_{k-h}(B)+A_k(F).
$$
Indeed a component entirely above $B$ starts at depth $i\in[0,d-k]$ with probability $\int_0^1 y^{i+k-1}(1-y)\,dy$, telescoping as shown. If it starts $h$ edges above the body root and reaches the body, its contribution is $r^d_{k-h}(B)$: all $d$ other vertices of the stem through the body root must have smaller labels than its starting vertex.

If $U^d(B)$ and $U^d(B')$ have identical expectations, their orders agree, from the largest nonzero coefficient. Cancel isomorphic children in their body forests $F,F'$. If any remain let $M$ be the largest remaining child order and $a,a'$ the counts at that order. For $k>M$, $\Delta A_k=0$, so descending from $n$ gives $\Delta r^d_j=0$ for $j>M-d$. At $k=M$,
$$
0=\Delta r^d_{M-d}+\frac{a-a'}{M+d+1}.
$$
The root term is zero if $M\le d$, and otherwise has absolute value strictly less than $1/(M+d+1)$ by the positive bound. Hence $a=a'$. In particular one body cannot have a unary root and the other a branching root (the former alone has a child of size $m-1$). Applying this to the shorter stem gives equality of the complete stem lengths. After this, the largest child size and multiplicity at the first branch are determined.

For explicit extraction, start with $d=0$. From $k=n-1$ downward, subtract the first term and all $r^d_j$, $j>k-d$, in the displayed formula, starting with $r^d_m=1/n$. Multiply the residual by $k+d+1$. Up to and including the largest child size the result is an integer (number of size-$k$ children) plus a number in $(0,1]$ if $k>d$, or the integer itself if $k\le d$. So take ceiling minus one if $k>d$. If zero children, the original residual gives the next $r^d_{k-d}$. At a nonzero count stop: if $k=m-1$ there is a unary root, so increase $d$ by one and repeat; otherwise the first branch is found. At $m=1$ the tree is a path.

Thus for any fixed collection containing at most one rooted tree of each order, trees built by taking a root with a multiset of at least two children from that collection and adding any unary stem are distinguished within the class. In particular the child shapes need not be paths.

## 2. Trees with at most one branching vertex are determined among all trees

For $n\ge2$, the number of leaves $L$ satisfies
$$
e_{n-1}=\frac{L}{(n-1)n}+\mathbf1_{\text{root unary}}/n.
$$
The only possibilities are cutting off one leaf from the root component, or a full child of order $n-1$. The stem gives the indicator. Let $d$ be the full unary stem length. For outdegree $c$ and depth $i$ put
$$
f_c(i)=\int_0^1 y^i[(1-y)^c-1+cy]\,dy.
$$
Then
$$
e_1=1+\sum_{\text{branch vertices }v} f_{c_v}(i_v).
$$
Indeed the singleton probability at $v$ is $\int y^{i_v}(1-y)^{c_v}\,dy$, and the remaining terms telescope along the edges, with $f_0=f_1=0$. For $c\ge2$, $f_c(i)>0$ decreases strictly in $i$, and $f_c(i)/(c-1)$ increases strictly in $c$ since the increments $f_{j+1}-f_j=\int y^{i+1}(1-(1-y)^j)dy$ increase with $j$. Since $\sum_{\mathrm{branch}}(c_v-1)=L-1$, for $L\ge2$ equality in $e_1\le1+f_L(d)$ holds precisely for one branching vertex. Then every child there is a path, so section 1 identifies the tree; $L=1$ is a path.

## 3. All trees with at most three leaves are determined among all trees

The remaining case has three leaves and two binary branches. At the first the children are a path and a fork $Y$, itself a chain of $h\ge1$ vertices ending at the second branch followed by paths of lengths $a\le b$ (orders). Since $f_2(i)=1/(i+3)$, the singleton count determines $h$ once $d$ is known. The unordered sizes of the two children are determined by their maximum and sum. If $|Y|$ is fixed then so is $a+b$ and the other path. For fixed sum, $\sum_v 1/(\mathrm{depth}(v)+1)=E_T(1)$ strictly increases as the shorter leg increases up to balance: each transfer replaces one deepest vertex by a shallower one. Thus $a,b$ are fixed.

It remains to rule out interchanging the roles of sizes $M>r$ between two candidates. Relative to the child forest $F$ at the first branch, write $s=xy$, $t=1-y$, $P_T=t+s\prod P_{\mathrm{child}}$, $P_F=\prod P_T$ (Burghart [Lemma 6, Theorem 9](https://arxiv.org/html/2302.08394v3), his $S_T$). The root probability is $r^d_k(B)=\int_0^1 y^{d-1}[x^k]P_B\,dy$ for $k\ge1$. In $P_F$, a coefficient of $s^{|F|-j}$ sums $t^{|A|}$ over antichains $A$ of removed fringe subtrees with total order $j$, directly by recursion.

The two pairs of lower legs must differ, with different sums $r-h$ and $M-h$. Let $j$ be the first length at which the counts of legs of length at least $j$ differ. Then $2\le j\le r$ and $j$ is at most one plus the longer leg length in each candidate: take the smallest unmatched leg length after cancelling common legs, and add one. Hence the lower branching vertex, whose fringe size is $a+b+1$, is not removable within budget $j$ in either tree. The single upper path has length at least $r$ in both. The deletion counts through $j$ are therefore obtained by multiplying $1+t(z+\cdots+z^\ell)$ over the three terminal paths of lengths $\ell$. At powers below $j$ these agree, and at $j$ the difference is a nonzero integer times $t$: multi-path deletions use only the common truncated lengths through $j-1$. Thus the leading $s$-term of $\Delta P_B$ is $c t s^{m-j}$ with $c\ne0$. Consequently $\Delta r^d_{m-j}\ne0$. But $n-j>M$ since $n=d+1+M+r$, so the triangular identity above forces this difference to be zero. This excludes the interchange.

### A second global class: after removing the initial stem, height at most two

Suppose $B$ is branching and every component of its child forest $F$ is a rooted star (a singleton is allowed). Let an arbitrary competitor have child forest $G$. Both have order $N=n-d-1$ and the same maximum component order $M$, with $S=N-M\ge1$. For each $1\le j\le S+1$, the coefficient difference
$$
c(t)=[s^{N-j}](P_G-P_F)
$$
satisfies $\int_0^1 y^{n-j-1}c(1-y)\,dy=0$. Indeed $n-j\ge M$, and the child contributions at order $M$ coincide by section 1.

If $G$ is also a forest of stars then the cancellation rule finishes the proof. Otherwise let $a$ be the least size of a non-star fringe tree in $G$. Let $c_i(H)$ count the fringe subtrees of order $i$ in a forest $H$. Then $c_i(F)=c_i(G)$ for $i\le\min(a,S+1)$. Induct on $i$: deletion of one size-$i$ subtree contributes $t c_i(H)$, and multi-deletions are determined by smaller counts, since all smaller nonleaf fringe subtrees are disjoint stars with their numbers of leaves prescribed.

If $a\le S$, consider $j=a+1$. The coefficient difference is $u t+q t^2$ with $u$ integral. Here $q>0$ counts the internal proper descendants of all size-$a$ fringe trees of $G$: the only newly variable multi-deletion chooses a size-$a$ subtree and one leaf outside it, with $q$ more choices in $G$ because size-$a$ stars have $a-1$ leaves each. These $q$ descendants are roots of disjoint smaller stars of size at least two. Matching counts requires those stars in $F$ too, disjoint there from a size-$a$ star. Hence $N\ge a+2q$. The integral condition with $K=n-a-1$ requires $u+2q/(K+2)=0$, impossible since $0<2q<K+2$.

Thus $a>S$, implying $M>S$, with a unique size-$M$ component in each forest. All non-leaf vertices other than the maximal star root in $F$ have fringe sizes $2,\ldots,S$. These counts agree, and there are the same total number of non-leaf vertices in $G$ because $c_1$ agrees. Therefore $G$ has exactly one non-star fringe tree, the size-$M$ component, and all other nonleaf vertices root stars of the same multiset of sizes as in $F$. Consequently $G$ is obtained by moving some size-$j$ stars ($j\ge2$) from the top level into the size-$M$ star, sending $j$ single leaves back up in exchange for each moved star. Each move increases $E_T(1)$ by
$$
(j-1)\left[\frac{1}{d+2}-\frac{2}{d+3}+\frac{1}{d+4}\right]>0
$$
from the depth formula. This rules out a nonempty move and proves the assertion.

### Extension: two branching vertices, the lower one binary

This whole class is distinguished internally even with arbitrarily many leaves. In fact the subclass in which the two branching vertices are adjacent is distinguished against arbitrary competitors.

For internal distinction write $U$ for the multiset of the $L-2$ upper terminal path lengths and $V$ for the two lower lengths, $v=\sum V$. Write $h\ge1$ for the number of vertices from the child on the lower branch through the binary vertex, inclusive; the one non-path child $Y$ has size $h+v$. Since $e_1=1+f_{L-1}(d)+f_2(d+h)$, $h$ is determined.

Set $D_H(z,t)=\prod_{\ell\in H}(1+t\sum_{j=1}^{\ell} z^j)$ for any multiset of path lengths. The polynomial $\sum_{j=0}^{|F|} z^j [s^{|F|-j}]P_F$ is
$$
D_{U\sqcup V}(z,t) + t(z^{v+1}+\cdots+z^{v+h})D_U(z,t).
$$
Indeed, an antichain either deletes only path suffixes, or removes one of the $h$ chain vertices and perhaps upper path suffixes. If two multisets first differ in their counts of lengths $\ge j$ at $j$, then the first differing coefficient of $D$ is $c t z^j$ where $c$ is the count difference, by truncating all lengths at $j-1$.

Compare candidates indexed by $1,2$ with the same expectations. If their $Y$ are isomorphic then the cancellation rule in section 1 forces all remaining paths to match. Otherwise, after cancellation the largest remaining size $M$ must equal at least one of the two $Y$ sizes, since the lists of remaining paths are disjoint. At all deletion budgets $j\le n-M$ the projection of the difference polynomial's $z^j$ coefficient against $y^{n-j-1}dy$, $t=1-y$, must vanish, by section 1 (only use $j\le |F|$). Thus a nonzero $c t+e t^2$ here is impossible whenever $|2e|<n-j+2$ or $c=0$.

If $v_1>v_2$, then $M=h+v_1$ and the second forest must have an upper path of length $M$, so the common bound $n-M\ge d+1+h+v_2$ holds. Put $j=v_2+1$. At budgets below $j$ the two terminal multisets must agree after truncation, and at $j$ the count difference must be $1$ to offset the second forest's $-t$. At budget $j+1$, the first term in the formula then has difference $c t+(L-1)t^2$: any differing multi-path deletion must use a length-$j$ suffix and one other leaf, and $j\ge3$. The second term contributes $c't-(L-2)t^2$. The resulting coefficient of $t^2$ is one, which cannot integrate to zero with any integer linear coefficient, as $j+1\le n-M$. Exchanging the indices handles $v_1<v_2$.

Suppose $v_1=v_2=v$, so $M=h+v$ and the upper lengths have a common sum $S$. If the upper lists coincide, balance of the two lower lengths is determined by $E_T(1)$ as before. Otherwise, if the total terminal multisets differ, their first discrepancy $j_C$ must satisfy $j_C\le S+1$: after cancelling common upper lengths, each remaining upper length would otherwise be accounted for by a lower length in the opposite tree, leaving at most one unmatched lower length on each side with equal sums. Write $j_U$ for the first upper discrepancy. The first difference in the displayed polynomial is at $\min(j_C,v+1+j_U)\le S+1\le n-M$, with a nonzero pure linear or quadratic term unless the two indices tie. In a tie the quadratic coefficient has magnitude at most two because at $j_U<j_C$ the upper discrepancy is exactly offset by the two lower lengths. This too is impossible as $M\ge3$. Finally, if the terminal multisets coincide, moving a length $\ell$ between levels changes its contribution to $E_T(1)$ by
$$
g(\ell)=\sum_{j=1}^\ell [(d+j+1)^{-1}-(d+h+j+1)^{-1}].
$$
The increments of $g$ decrease strictly, so the sum for two lower lengths of fixed total determines their balance. This determines both lists.

To see the assertion for adjacent branching vertices, the one-branch case is recognized by the maximum in section 2. Among all remaining trees with $L\ge3$ leaves and fixed stem, the next maximum of $e_1$ occurs precisely for first degree $L-1$ and an adjacent binary branch. For first degree $r\in[2,L-1]$, merge all remaining surplus into one branch at depth $d+1$ for an upper bound $1+f_r(d)+f_{L-r+1}(d+1)$. For $r<L-1$ the sum is strictly smaller than at $L-1$: it is convex in $r$ by increasing increments, and the value at $2$ is strictly smaller than at $L-1$ for $L>3$ by comparing the increments at depths $d,d+1$. For $L=3$ only $r=2$ is possible. The fixed surplus then leaves exactly one lower binary vertex, and its depth is determined.

## 4. An exponential class: non-leaves form a downward path from the root

These trees are distinguished within the class. For $n\ge2$ use the path $v_1,\ldots,v_r$ of non-leaves, root first, and let $a_i$ be the number of leaf children of $v_i$. Necessarily $a_r\ge1$, and $r=n-L$ is known. This gives $2^{n-2}$ rooted trees at size $n$, by compositions of $n-1$.

The following argument applies also to rearranging a fixed multiset of side forests $F_i$ along a spine, one at each vertex, when equal orders imply isomorphism. In either case the total product $\prod_i P_{F_i}$ is fixed: for the original class it equals $(s+t)^L$, even when the unordered list of leaf counts changes. Write $m_i=1+|F_i|$. For any interval $[i,j]$ a component containing exactly these spine vertices contributes
$$
\int_0^1 y^{i-2}s^{j-i+1}\left(\prod_{k=i}^j P_{F_k}\right)t^{\mathbf1_{j<r}}dy.
$$
Its degree is $k=\sum_{l=i}^j m_l$ and its top coefficient is $1/(k+i-1)$ if $j=r$, or $1/[(k+i-1)(k+i)]$ otherwise. If two arrangements first differ at $p$ and last at $q$, then $p<q$. Intervals containing all of $[p,q]$ have identical products. All other changed intervals are contained in $[1,q-1]$ or $[p+1,r]$. Each of these two intervals has different degree in the two candidates. At the largest of the four degrees only these two intervals can contribute to the difference. Components off the spine occurring in changed side forests have strictly smaller order, since each such side forest belongs to one of these intervals. In a tie of the two intervals at degree $k$ the top coefficient magnitudes $1/(k+p)$ and $1/[k(k+1)]$ are different, as $k\ge q-1\ge p$ and $k\ge2$. Thus no equality is possible.

## 5. A local replacement obstruction and arbitrarily complicated bodies

Consider two trees of order $n$ obtained by attaching forests $F,G$ each of order $r\ge1$ to the same vertex of an otherwise common rooted tree. If
$$
n>2r,\qquad n> r\binom{r-1}{\lfloor(r-1)/2\rfloor},
$$
then equality of expectations implies $F\cong G$. In particular, after adding enough unary ancestors an arbitrary given tree is distinguished even among all rooted trees: section 1 identifies the entire stem, so the two competing bodies have the same order and the stated replacement bound applies.

Proof: for nonisomorphic forests the polynomials $P_F,P_G$ differ by Burghart's Theorem 9. Equivalently, each $P_T$ is monic in $s$, is $s^{|T|}$ modulo $t$, and has constant coefficient $t$, hence is Eisenstein at $t$; factorization and the grafting recursion recover any forest. Write $c(t)s^j$ for the highest differing term in $P_F-P_G$, $j<r$. At the full root the leading difference is $c(t)s^{n-r+j}$: propagate upward by multiplying by $s$ and the products of the unchanged side branches, each monic. Every proper ancestor on the propagation path except the full root has lower differing degree. Inside the replacement the degree is at most $r$. Therefore setting $K=n-r+j>r$, the difference at order $K$ is
$$
\int_0^1 y^{K-1}c(1-y)\,dy.
$$
If $b$ is the least power of $t$ present in $c$, its coefficient has absolute value at least one. Write $B_i=\int_0^1 y^{K-1}(1-y)^i\,dy$. Higher powers with the opposite sign count subsets of $j$ vertices of just one forest, hence their total contribution is at most $\binom rj B_{b+1}$. If any exist, then $b+1\le r-j$, so $B_{b+1}/B_b=(b+1)/(K+b+1)\le(r-j)/n$. Since $(r-j)\binom rj=r\binom{r-1}j<n$, cancellation is impossible.

For fixed leaf count a different bound avoids exponential dependence on $r$. It is enough that $n>2r$ and $n-r\ge 8L5^{L-1}$ if the replacement forests have at most $L$ leaves each. To see this, put $B_T=(1-s)^\ell P_T$ for a tree with $\ell$ leaves. Its coefficient absolute sum is at most $4\cdot 5^{\ell-1}$. A path of order $a$ gives $B_T=t(1-s^a)+s^a(1-s)$, proving the base case. For any other tree with $a$ vertices through the first branch and its $c\ge2$ branches $T_i$,
$$
B_T=t(1-s^a)(1-s)^{\ell-1}+s^a\prod_i B_{T_i}.
$$
The absolute sum is at most $2^\ell+(4/5)^c5^\ell\le(4/5)5^\ell$. Products extend the bound to forests; the same bound with $L$ in place of $\ell$ holds after multiplying by additional $(1-s)^{L-\ell}$. Thus the leading coefficient $c(t)$ above, unchanged up to sign by multiplying by $(1-s)^L$, has absolute sum at most $8\cdot5^{L-1}$. Its degree is at most $L$ because each boundary is an antichain. Hence the total relative contribution from powers higher than $b$ is bounded by $8\cdot5^{L-1}L/(K+b+1)<1$.

## 6. A family differing at only orders 1 and 2

Let $W(F)$ graft the forest onto a new root. Set $A_0$ to the two-vertex path, $B_0$ to two isolated vertices, and recursively
$$
A_{j+1}=W(A_j\sqcup W(B_j)),\qquad B_{j+1}=W(B_j\sqcup W(A_j)).
$$
For $j\ge1$ these are rooted trees on $2^{j+2}-2$ vertices. They satisfy exactly
$$
E_{A_j}(x)-E_{B_j}(x)=\frac{j!^2}{2(2j+1)!}(x^2-2x).
$$
Indeed put $Q_F=\sum_v y^{d(v)}(P_{T_v}-1)$, additive on forests, so $Q_{W(F)}=P_{W(F)}-1+yQ_F$ and $E_F(x)-E_F(1)=\int Q_F\,dy/y$. Write $p_j=P_{A_j}-P_{B_j}$, $q_j=(Q_{A_j}-Q_{B_j})/y$, $z=x-1$, $H=y(1-y)$. Then $p_0=-zH$, $q_0=z(xy-(1-y))$, and
$$
p_{j+1}=xH p_j,\qquad q_{j+1}=x(1-2y)p_j+H q_j.
$$
Thus $q_j=zH^j[xy-(1-y)-(1-2y)(x+\cdots+x^j)]$. Reflection $y\mapsto1-y$ kills the last term, and the integral of the rest is $z^2 j!^2/[2(2j+1)!]$. Subtract the value at $x=0$ to get the stated difference. Therefore retaining only expected counts at orders $\ge3$ fails for arbitrarily large trees. This is not a collision for Conjecture 6.9.

## 7. A stronger forest collision and why grafting it fails

The additive bivariate $Q$ itself can agree on different forests, so equality persists even when the vertices are all considered with any common number of added ancestors. Use juxtaposition for disjoint union. For arbitrary forests $D,M,Z$ define $A=W(MD), B=W(D), C=W(DZ)$ and
$$
F=W(A)\,W(BZ)\,W(MC),\qquad G=W(MB)\,W(AZ)\,W(C).
$$
Their immediate child forests combine to the same forest. Also $P_A+P_B P_Z+P_M P_C=P_M P_B+P_A P_Z+P_C$ by the grafting recurrence. Hence $Q_F=Q_G$. Direct expansion gives
$$
P_F-P_G=s^3t^2 P_D(P_M-1)(P_Z-1)(P_Z-P_M).
$$
For $D$ empty, $M$ a singleton and $Z$ a two-vertex path, the orders are both 12, and the difference is $s^4t^2(s+t-1)^3(1+s)$. After grafting, the expected-count polynomials differ: only the root contribution changes, and for any $x>1$ its integrated difference is positive. This is a forest identity, not a tree counterexample.

## Checks and limitations

There is also a targeted finite check of the near-pair construction, not an enumeration of all trees of the indicated output orders. Write $R(A,B)=(W(A\,W(B)),W(B\,W(A)))$. For each of $j=1,2,3$, no two distinct input forests of orders individually at most 18 yielded equal expectations in the two outputs of $R^j$. The largest output orders covered in those three families are 38, 78, 158.

To reproduce in the temporary directory (the C++ source imports modular arithmetic from `rectangle.cpp`):

```
clang++ -std=c++17 -O3 -Wall liftsearch.cpp -o liftsearch
./liftsearch 18 MU MUMU MUMUMU MMEU
```

There were 7,421,146 forest types including the empty forest. All four words returned zero matching signatures. Here `U` grafts each side; `M` takes $(A,B)$ to $(A\,W(B),B\,W(A))$ and `E` is the same with an extra leaf inside each new $W$. The program reads the letters left to right. For a variable $\delta=(\Delta P,\Delta Q)$, grafting acts by $(s\Delta P,s\Delta P+y\Delta Q)$; `M` with extra forest $D$ acts by $(t\Delta P,t\Delta Q-sP_D\Delta P)$. Thus equality of the expected counts would imply equality of two single-forest signatures: apply this linear transformation to $(P_F,Q_F)$, divide the second component by $y$, integrate, and evaluate at a fixed $x$. The test computes this signature modulo $2^{61}-1$ at $x=16493981117451$. Lagrange quadrature at $y=1,\dots,24$ was checked for all monomials through degree 23, sufficient since before dividing by $y$ the degree is at most input order plus the number of `M` and `U` steps (count `E` as two). The code checks the three known near-pair differences against the modular values. No matching modular signatures suffices for a negative result on this family; matching modular values would need exact checking. Earlier, `./liftsearch 17 U MU MUU MUMU EU MVU DU FU MUVU MMU MMEU` also yielded zero candidates; `V` appends a common leaf, `D` and `F` mean `M` with a two-vertex path or two isolated vertices inside. These are computational checks, not formal verification.

`python3 verify.py` checked the stem/largest-child extraction and singleton extrema for all 7,813 rooted trees through order 12, the root bound there for external depths 0 through 4, the order-12 bivariate forest example and its graft, and the displayed near-pair difference via exact arithmetic through $j=4$ (orders 2, 6, 14, 30, 62), including all label permutations for both six-vertex trees. This is supplementary to the proofs. I explored other swaps and integral identities without finding a full tree collision. An optional longer search for solutions to auxiliary beta-ratio equations was stopped before exhausting its parameter grid; no negative conclusion relies on it. No implication about completeness for general rooted trees follows from the bivariate invariant alone.
