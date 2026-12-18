# Removing all stationary cycle choices by summing a physical bit

This is an exact scalar result on a family of simple cubic SAT
networks, with a dense version at common Cauchy shifts. It continues
[Long reads, Section 3](long-reads.md). We give a construction with
linearly many stationary rings, no small balanced cut of the truth
table, and no stationary ring choices left to enumerate.

## 1. A local sum before the deformation

Use the [six-variable site](ring-response.md) with forbidden triples
\((0,b_j,c_j)\), bits numbered from zero, \(c_2=0\). The first two
ports of clause \(j\) use \(u_j,u_{j+1}\), where \(u_6\) is the next
site's \(u_0\). The third ports use \(u_{2,4,5,0,3,1}\) respectively,
except that clause two reads a matched export \(u_5\). Write
\(K_k(a,z)\) for the two by two matrix of private counts at label
\(k=(b,c)\), read value \(a\), own export \(z\), with stationary
indices \(u_0,u_6\). It extends affinely in \(a\). For the open test,
flatten the four matrices as four rows, in order \(00,01,10,11\).

Arrange \(m\) cells by a permutation \(\tau\). Each cell contains a
first site reading its own export, then a live site reading another
live export according to an arbitrary permutation \(\pi\). Self-reads
are physical clauses on three distinct variables \(u_2,u_3,u_5\).
There are \(12m\) variables and as many clauses. Each variable occurs
once in each of the three roles. For the dense polynomial deform only
the reads of the live sites, keeping the first sites intact.

Call the first site a reset if
\[
 H_k=K_k(0,0)+K_k(1,1)=v_k w_k^t
\]
has rank one. Use integral factors by taking a primitive column.
For \(U=(1,56)\) the two summands are
\[
 \begin{pmatrix}4&7\\3&6\end{pmatrix}
 +\begin{pmatrix}10&10\\11&11\end{pmatrix}
 =\binom11(14,17).
\]
The row differences \((1,1)\) and \((-1,-1)\) cancel exactly.
For \(V=(3,50)\) the corresponding identity is
\[
 \begin{pmatrix}1&3\\2&6\end{pmatrix}
 +\begin{pmatrix}7&7\\14&14\end{pmatrix}
 =\binom12(8,10).
\]
Their open determinants are \(-27,-56\) respectively. Closing
one physical read and changing the order of summation creates the
rank drop. The argument also works when no self-read is desired.
Use the two successive sites \((63,25),(44,48)\) reading each
other, whose open determinants are \(-8,-2\). The matching trace
of the product in [Closed reads](closed-reads.md) is
\[
 \begin{pmatrix}150&62\\151&63\end{pmatrix}
 +\begin{pmatrix}298&298\\297&297\end{pmatrix}=\binom11(448,360).
\]
All examples use only the stated physical bits.

**Theorem 1.** Let the reset in cell \(i\) have factors \(v_i,w_i\).
Live labels \(k_i\) are unrestricted in this geometry. For any
functions \(f_i(z)\) used as the reads in the affine extensions,
the full scalar is
\[
 Z=\sum_{z\in\{0,1\}^m}\prod_i Q_i(f_i(z),z_i),\qquad
 Q_i(a,z)=w_i^t K_{k_i}(a,z)v_{\tau i}.                       \tag{1}
\]
At zero it takes polynomial time for every \(\tau,\pi\).
With the legal residual packing of Long reads the dense sum takes
\(2^L\operatorname{poly}(M)\) time in polynomial space, at all
Taylor orders. Both bounds are independent of the number of rings.

**Proof.** Hold all live exports fixed. In the stationary trace
each factor \(v_i w_i^t\) separates its two neighbours. Multiplying
and closing the trace gives exactly (1), even for a single cell
on a ring. At zero compose matrices \(Q_i^t\) along each cycle of
\(\pi\) and multiply their traces. For dense reads pack consecutive
edges of these same cycles. A packet is evaluated over one common
word on its columns. Only its entering and leaving bit are kept,
then the two by two products and traces complete the sum. Bundled
short cycles are summed inside their common packet. The diagonal
batches, isolated crossings, slot count and label loads follow
[Long reads, Section 3](long-reads.md) with \(m=\Theta(M)\).
The degree in the common shift is at most \(m(2L-1)\). No change
of denominator is required. \(\square\)

**Corollary 2.** Whenever all \(Q_i\) split as \(A_i(a)B_i(z)\),
every partition of the live rows and columns into matching packets
works, including a predetermined legal packing unrelated to cycle
order. Multiply the packet scalars
\[
 \sum_{z_C}\prod_{i\in R} A_i(f_i(z_C))\prod_{j\in C}B_j(z_j).
                                                               \tag{2}
\]
Each physical column belongs to exactly one packet. Every use of
it sees the same value. At zero this specializes to the product
over \(i\) of the dot products \(A_i\cdot B_{\pi i}\).

With all resets \(U\), the following live labels give
\[
 Q_{(8,56)}=\binom{293}{338}(1,2),\qquad
 Q_{(21,56)}=\binom{400}{496}(1,1),\qquad
 Q_{(63,25)}=\begin{pmatrix}282&338\\468&462\end{pmatrix}.
\]
The third determinant is \(-27900\). The first two open live
determinants are \(-16,-64\). With resets \(V\), the live label
\((53,11)\) has open determinant \(18\) and gives
\(\binom{34}{52}(7,9)\). In particular using only the first
\(U\) example gives
\[
                         Z(0)=969^m.                           \tag{3}
\]
With one each of the first two live labels, matching them locally
gives \(868224\), exchanging them gives \(878352\).
Thus the wiring matters even for (2).

## 2. Simultaneously many rings and large rank on every balanced cut

**Theorem 3.** For all sufficiently large even \(m\) one can take
\(\tau\) entirely transpositions, and a derangement \(\pi\), in (3)
so that every cut with at least \(4m\) variables on each side has
rank \(2^{\Omega(m)}\) over every field for the satisfaction table.
The full scalar at zero and at dense shifts still obeys Theorem 1
and Corollary 2.

**Proof.** Regard both permutations as directed arcs on cells.
The set of vertices in a subset is specified by one start per
stationary ring and the set of changes on its arcs. Thus there are
at most \(2^{m/2}\sum_{j\le m/64}\binom mj\) subsets with at most
\(m/64\) stationary crossing arcs. For a fixed subset \(S\) of size
between \(m/4\) and \(3m/4\), a uniform \(\pi S\) has at most
\(m/64\) symmetric difference from \(S\) with probability at most
\(\sum_{j\le m/64}\binom mj/\binom m{|S|}\).
The product is at most
\((m+1)2^{m(1/2+2H_2(1/64)-H_2(1/4))}=o(1)\).
Here \(H_2(1/64)<1/8\) and \(H_2(1/4)>3/4\), the latter by
\((4/3)^3>2\). Derangements have probability at least \(1/3\).
Choose a permutation satisfying both requirements. Connectivity
can also be imposed. A disconnected union has a common invariant
set consisting of \(k\) transpositions, \(1\le k\le m/4\).
The union bound is at most
\(\sum_k\binom{m/2}k/\binom m{2k}\le\sum_k1/\binom{m/2}k=o(1)\),
separating \(k=1\) and using the second binomial for the rest.

Number the local variables from zero to eleven, first the reset
then the live site. With both remote inputs set to one, every
pair \((i,j)\) below admits a restriction to determinant \(\pm1\).
The third number is the mask of ones on the other ten variables,
bit zero least significant.
\[
\begin{array}{rrrr}
(0,1,176)&(0,2,170)&(0,3,164)&(0,4,132)\\
(1,5,132)&(1,6,132)&(6,7,1540)&(6,8,1540)\\
(6,9,1156)&(6,10,132)&(9,11,132)&
\end{array}
\]
These form a spanning tree, as is also checked directly by the
listed edges. If \(m/1024\) or more cells are split, retain an
independent subset of at least a fifth of them, set all other
cells to ones and apply one separated pair per retained cell.
A cell set to ones always satisfies its clauses since the first
literal forbids zero. The product restriction gives the rank bound.

Otherwise each side contains at least \(m/4\) whole cells. From
the arcs crossing the set of whole cells on one side discard the
at most \(4m/1024\) incident to split cells. Greedily select an
induced matching of linear size. Each selection discards at most
40 directed arcs meeting the closed neighbourhood of its ends.
Use these restrictions, leaving the indicated bit \(x\) free.

| role | bit | mask | local truth value with remote inputs \(y,z\) |
|---|---:|---:|---|
| stationary tail | 11 | 388 | \(x\lor y\) |
| stationary head | 0 | 276 | \(1\) |
| matching tail | 8 | 2180 | \(x\lor z\) |
| matching head | 11 | 260 | \(1\) |

The head is identically satisfied for either value of either remote
input, including a reverse or parallel connection. The tail depends
only on the selected input. Each edge therefore gives a two by two
OR matrix with determinant \(-1\). Set the rest to ones and take
the tensor product. This proves the bound. \(\square\)

## 3. Reproducibility

Run **python -B experiments/reset_cells.py** from the research root
with NumPy and assertions enabled. The [checker](../experiments/reset_cells.py)
constructs the tables from clauses and verifies the small restrictions
and the one-cell count on all 4096 words. Among 1602 full open rank
labels, 40 are resets. There are 4608 ordered triples of left reset,
full open rank live site and right reset giving a split response,
116 with identical resets. Adjacent triples must share their reset.
The [record](../results/reset_cells.json) gives the options indexed
by both neighbours. It compares 75 sums against unreduced traces over
8256 export assignments, including 42 split cases, at \(T=0,17,-13\)
with \(L=8\) modulo \(2^{112}\). The proof of the asymptotic claim
uses the explicit masks and the probabilistic argument.
The results here are outside Lean.

## 4. Partial resets with an exact cost for the remaining links

**Theorem 4.** In Theorem 1 allow arbitrary non-reset first sites at
\(k\) cells. The full scalar at zero or on the common dense packing
is computable at polynomial precision, in polynomial space at time
exponent
\[
 O\left( \frac{M^{7/8}+k}{\sqrt{\log(2+M)}}\right).             \tag{4}
\]
One can replace \(k\) by the following often smaller number \(e\).
After forming the residual network below, take the maximum, over
connected components, of edges minus vertices plus one. Loops count
once and parallel edges retain multiplicity. At zero use the graph
with ungrouped live sites if desired. In particular the target
\(M/(\log M)^{11/20}\) holds for \(e=O(M/(\log M)^{1/20})\).
There is also a direct \(2^{e+O(L)}\operatorname{poly}(M)\) algorithm
in polynomial space. At zero one may take \(L=1\) in this last bound.

**Proof.** On a non-reset site use the trivial two-term decomposition
\(H=\sum_b H[:,b]\,e_b^t\). This gives one shared bit between
the preceding live site and the current live site, with no independent
second copy. Equation (1) still holds conditional on these bits.
Consecutive matching packets are vertices linked by one physical
bit per boundary as in Theorem 1. Bundled short cycles use one
vertex with no matching links to other packets. Add the actual
non-reset bits between their incident vertices. Every vertex has
degree \(O(L)\) and any entry can be computed in \(2^{O(L)}\)
polynomial work. At zero one can instead use one live vertex per
site with one incoming and one outgoing matching link. These two
versions define the respective graphs for \(e\).

Within a connected component choose a spanning tree, retaining a
bit for each edge outside the tree. Only \(e'\le e\) such edges
occur by construction. Each originally disjoint packet cycle
contributes one independent cycle, and adding links that join
different components creates no extra cycle. A component contains
at most \(k+1\) such original cycles. In particular \(e\le k+1\)
since joining \(c\) original components uses \(c-1\) links. Guess
the \(e'\) bits and sum along the tree by ordinary two-entry
messages. This proves the direct bound.

For the faster bound, split the spanning tree into connected bins.
Give a vertex weight one plus its degree and take threshold
\(M^{2/3}\). Accumulate unassigned child subtrees from the leaves
and close a bin whenever the threshold is reached. The largest
weight is \(O(LM^{2/3})=O(M^{3/4})\) for sufficiently large \(M\).
The total weight is \(O(M)\). Thus only \(O(M^{1/3})\) tree links
cross bins, and there are at most \(e'\) additional links. Inside
a bin sum all internal assignments directly at time exponent
\(O(M^{3/4})\). The entry still uses the original precision.
Use one binary digit per bin after fixing the desired coefficient
degrees, as in [Joint contraction](joint-contraction.md). This
costs exponent \(O(M^{1/3}\log M)\). It suffices to compute each
Boolean sum at the number of crossing bits plus one in precision.
At scale a sufficiently large multiple of \(M^{7/8}+e'\), the
subdivided network has maximum degree below the \(9/10\) power
of its scale, since \(3/4<(7/8)(9/10)\). The Boolean bound and
digit accounting of [Loop interaction, Proposition 6](loop-interaction.md)
give (4). Multiply independent answers in the original ring.
All computations may be streamed. \(\square\)

For example one may take linearly many non-reset sites and still
use the direct bound if they join distinct scalar packet components
as a tree. More generally it is permissible to reduce the graph
**after** summing actual internal bits. Contract leaves, compose
degree-two paths, and replace a two-terminal matrix admitting an
integral outer product by its two unary factors. Discard resulting
scalar components by multiplying their values into the answer.
Recompute the excess on the smaller graph. These operations preserve
(4) if the preprocessed entries still have the stated oracle costs.
For leaves and paths this follows by two-entry messages. For an
integral outer product test before modular reduction one may use
the primitive row rule at zero, or at dense shifts verify a supplied
factorization as a polynomial identity. Vanishing determinant alone
over a finite precision ring is not used.


The same checker performs 27 further comparisons with one, three or
four non-resets on four cells. It sums the real feedback bits,
passes two-entry tree messages, and compares against the original
eight-site trace. This includes self-loops, parallel edges, a tree
and dense mixing inside each matching cycle. These small tests
exercise the direct algorithm, not the asymptotic Boolean solver.
