# Exact messages on the saturated triangle layer

Consider the triangle multigraph of [Four passages, §5](four-passage.md).
There are $n$ rows of three distinct variables each, each of the
$n$ variables occurs three times, and $A$ is the incidence
matrix (rows by variables). For a prescribed vector $b\in\{0,1\}^n$
write
$$
 Z(b)=\sum_{x\in\{0,1\}^n}[Ax=b].
$$
The arithmetic in the test is ordinary integer arithmetic. The top
layer $c_{2n}$ is $Z(\mathbf1)$. More generally
$c_{2(n-h)}=\sum_{|b|=n-h}Z(b)$ because an independent set hits
each row at most once and touches two edges per hit. This includes
zero coefficients from divisibility. We target the **single top
layer** directly, without interpolating the lower layers. In the
parsimonious compiler of [Central truth, §§1–2 of the construction](central-truth.md)
it already gives the entire original input count.

## 1. A quotient with binary coordinates

Partition the **variables** into parts $C$, let $A_C$ keep
all rows and just those columns, and take rational ranks throughout.
Let $s=\max |C|$, $\nu=n-\operatorname{rank}A$, and put
$$
 d=\sum_C\operatorname{rank} A_C-\operatorname{rank} A
   =\nu-\sum_C\dim\ker A_C.                                      \tag{1}
$$

**Theorem 1.** Each $Z(b)$ can be computed in polynomial space and
time $2^{d+s}\operatorname{poly}(n)$, using the same selected
message positions for all $b$.

**Proof.** Introduce the actual contributions $y_C=A_Cx_C$.
Solve the system
$$
 y_C\in\operatorname{im}A_C,\qquad \sum_C y_C=b.                 \tag{2}
$$
Reject inconsistency. The sum map from the direct sum of the images
has image $\operatorname{im}A$, so the dimension of the solution
space is $d$. Select $d$ independent coordinate rows of any
matrix of direction vectors. All coordinates of an actual solution
are bits by nonnegativity and $b\le\mathbf1$. Thus enumerate
just these $d$ bits, reconstruct the unique full candidate by
(2), and reject any nonbinary entry. Internal rows are fixed
and never needed as pivots. For each surviving candidate multiply
$$
                \prod_C \#\{x_C:A_Cx_C=y_C\}.                   \tag{3}
$$
These factors can be computed one at a time by streaming local
words. The local preimages form a Cartesian product and the fibers
for different candidates are disjoint. Gaussian elimination and
all counts require polynomial bit lengths, by minor bounds and
the trivial $2^n$ bound on the count. This proves the claim.
$\square$

One may impose all valid affine constraints on each local word
$y_C$ before selecting coordinates. For example require every
internal row to be exact and every local contribution to be at
most its target. Enumerate local words and retain an affine basis
by incremental elimination. An empty list gives zero. In (2)
replace the images by these affine hulls and use their direction
spaces in the dimension formula, subtracting the dimension of
their sum. This can only reduce $d$. Equation (3) still checks
the full, possibly nonlinear, support. The additional work is
$2^s\operatorname{poly}(n)$. This refinement can depend on $b$.

### A complementary way to remove tests

After imposing the local constraints just described, let $D_C$
be each direction space restricted to the crossing rows, and
$q=\dim\sum D_C$. Choose $q$ independent coordinate rows
on that sum and check the target is in the affine sum first.
Only those $q$ original tests need be wired. Indeed the
difference of a proposed sum from the target belongs to the
direction sum, where projection to the retained rows is injective.
Keep each retained test at one of its participating parts. The
others send one actual bit per contributing part. This needs at
most $2q$ Boolean wires. The two dimensions are complementary,
$d+q=\sum_C\dim D_C$ for the refined version. A small $d$
and a small $q$ give different algorithms.

For $s\le n^{3/4}$ this second construction, with the Boolean
contraction hypothesis used in [Central truth, Theorem 3](central-truth.md),
costs time of base-two logarithm
$$
                 O((n^{7/8}+q)/\sqrt{\log(2+n)}).                \tag{4}
$$
Pack whole parts greedily in bins of capacity $2\lceil n^{3/4}\rceil$,
internalizing wires within a bin. There are $O(n^{1/4})$ bins,
degree $O(n^{3/4})$ per bin by bounded occurrence. Evaluate
a local integer count by enumerating its variables, checking
local tests, retained tests and outgoing bits. At fixed external
bits its bit length is at most the bin size plus one. Choose one
binary digit per bin, contract the Boolean digit predicates and
restore powers of two. The choices cost $O(n^{1/4}\log(2+n))$
in the exponent. The Boolean count at fixed digits needs at most
$2q+1$ bits. Degree and entry work exponent fit the $9/10$
power of a sufficiently large constant times $n^{7/8}+q$.
Subdividing wires by equality only costs a constant factor.
This proof uses the source contraction bound only in (4). In
particular we do **not** assume that a dense reconstruction map
from the $d$ bits in (2) can be evaluated with $O(d)$ wires.

## 2. A linear number of local freedoms can cost one transmitted bit

Use three external bits $a,b,c$ on the first three rows, respectively,
of the following cell on private bits numbered 0 through 4.
$$
              01,\quad 02,\quad 13,\quad 024,\quad134,\quad234.
$$
Each row sums to one. Subtract the last two rows and then the
fourth and sixth. This gives $x_1=x_2,\ x_0=x_3$. Hence
$a=b=c=x_4$ and $x_0+x_1=1-x_4$. These identities are
equivalent to the original equations over the rationals as well.
The private homogeneous nullity with fixed ports is one. The
two words for 000 are 01100 and 10010, and 111 gives 00001.
Every private variable occurs three times. The five columns are
different.

Take **any** connected cubic bipartite multigraph with $t$
vertices on each shore. Put a cell at each left vertex and a bit
at each right vertex. Use the edges to attach the ports, one
per edge. Even for parallel edges the variables in a row are
distinct. We obtain $n=6t$ variables and rows. The external
bits are all equal by connectivity. With each private set as one
part and the external bits in singletons,
$$
 \nu=t+1,\qquad d=1,\qquad Z(\mathbf1)=2^t+1.                   \tag{5}
$$
There are $3t$ crossing rows. With only the independent local
constraints, the $t$ cell directions are indicators of their
three ports, as are the $t$ external directions. Their sum has
dimension $q=2t-1$ by connectivity. Thus keeping a basis of
row tests alone can miss the savings. The two message words
have very different weights.

## 3. A limitation for every small partition, even with exact supports

**Theorem 2.** For all sufficiently large $t$ there exist
cubic systems on $n=3t$ variables for which **every** partition
into parts of size at most $n^{3/4}$ has at least
$2^{t/4}$ distinct globally realizable messages in (2) at
$b=\mathbf1$. This holds even if the parts are chosen after
seeing all the solutions. In fact (1) gives $d\ge 9t/10$.
The example concerns the number of messages, not the time for
computing their sum by other means.

**Proof.** Use a cubic bipartite multigraph on $t+t$ vertices
with distinct edge identities. Make its $3t$ edges the variables.
Take the three incident variables as a row at each vertex, and
repeat every left row once. All occurrence counts are three.
Solutions are perfect matchings with multiplicity. Repeated rows
are allowed in the triangle model. The homogeneous kernel on a
part of edges is the ordinary circulation space of that subgraph,
since we may negate the right rows and ignore duplicated rows.
A connected component on $v$ incident vertices with $e$ edges
has dimension $e-v+1$, by independence of the tree columns
and the one row dependence. Globally $\nu\ge t+1$.

Here are details ensuring many matchings and few local circulations
simultaneously. In the uniform pairing of $3t$ left to $3t$
right sockets, the expected number $P$ of perfect matchings is
$$
        \mu=9^t/\binom{3t}{t}\ \ge (4/3)^t .
$$
Choose one socket per vertex for a prospective matching. The
probability of exactly pairing those sets gives the formula,
and the binomial bound follows from the probability of $t$
successes at bias $1/3$. Planting such a uniformly chosen
matching and pairing the remaining sockets independently gives
the size-biased law $P/\mu$ relative to uniform. Consequently
$\Pr_{\rm planted}(P<\mu/2)\le1/2$.

In the planted law a specified compatible set of $k=o(t)$
socket pairs has probability at most $(2/t)^k$, conditioning
on the choice of sockets (incompatible pairs have probability
zero). With probability tending to one every vertex set of
size $v\le 2(3t)^{3/4}$ spans at most $(1+1/100)v$ edges.
Indeed for $k=\lfloor1.01v\rfloor+1$ a union bound is
$$
 \binom{2t}v \binom{3v}k (3v)^k(2/t)^k
       \le [C(v/t)^{1/100}]^v.
$$
This sums to $o(1)$ using the maximum allowed $v/t$.
Also there are at most $\sqrt t$ cycles of length at most
100 with probability tending to one. For each fixed length
$j$ the expected number is at most
$(2t)^j9^j(2/t)^j$, enumerating vertex lists and ordered
sockets, including length two. Apply Markov's inequality.
We can therefore choose one graph with both properties and
$P\ge\mu/2$.

For every allowed partition, the sum of the component vertex
counts over parts is at most $6t$. For each cyclic component
$v\le e$, so the sum over **cyclic** components is at most
$3t$. There are at most $\sqrt t$ such components of size
at most 100 since all their cycles use disjoint edges. There are
at most $3t/100$ larger ones. Thus the total local nullity is
at most $3t/100+\sqrt t+3t/100\le t/10$ eventually, proving
the bound on $d$. Each fixed message has at most $2^{t/10}$
preimages by independent coordinates on the local kernels.
As $(4/3)^5>4$, the claimed message count follows. This last
argument counts actual messages even if every affine relaxation
is replaced by the true local or global support. $\square$

The duplication of one shore also identifies a concrete residual
sum. On these inputs $Z(\mathbf1)$ is the permanent of the
bipartite multiplicity matrix. Enumerating every message loses
even when all spurious solutions have been removed. This motivates
summing families of matchings at once.

## 4. A signed sum that does not list the messages

Suppose the rows have a specified subset $D$ meeting each
column exactly once. Finding such a subset is a transposed
exact-one problem. Here it is supplied, as in Theorem 2.
Necessarily $|D|=n/3$. Make the other $2n/3$ rows vertices
of a cubic multigraph $G$, one edge per variable between its
two remaining occurrences. Write $B$ for these rows and $F$
for the rows in $D$, now over $\mathbb F_2$. Let
$$
 C=\ker B,\qquad K=C\cap\ker F,\qquad h=\dim C-\dim K.
$$
Solve the affine equations $Bx=\mathbf1,\ Fx=\mathbf1$
over this field. If impossible return zero, otherwise use any
solution $x_*$. For a perfect matching of $G$ it suffices
that $Fx=\mathbf1$ modulo two. Each discarded row then receives
at least one hit. There are exactly $n/3$ hits in total, so
each receives precisely one.

Choose a cyclic order of the three incident edge ends at each
vertex. Concatenate the lists, with any cyclic starting points,
in any vertex order. Draw the paired ends as chords of a circle.
Use the binary quadratic
$$
                 Q(x)=\sum_{e,f\ {\rm crossing}}x_ex_f          \tag{6}
$$
with each unordered pair counted once. Let $r$ be the rank
on $K$ of its polar form $Q(u+v)+Q(u)+Q(v)$.
Optionally add any quadratic monomials on pairs in the same
**discarded** row before computing $r$, since those products
vanish on the target. Keep the chosen order and additions explicit.

**Theorem 3.** The exact saturated count can be computed with
$2^{h+r}$ signed Pfaffians and polynomial extra work per term,
in polynomial space. The same bound holds for arbitrary integer
edge activities of polynomial bit length. The number of terms
is the exact Fourier support of this particular correction on
the affine parity space before restricting to matchings.

**Proof.** The Pfaffian with vertices in the chosen order and upper
entries equal to the sums of edge weights between each pair of
vertices contributes a sign $(-1)^{Q(x)}$ for each matching
before optional additions. Indeed sorting the endpoint list of
paired vertices gives one inversion per crossing modulo two, with
nested pairs contributing two. Matched edges have disjoint endpoints
so the individual port orders do not change the actual signs.
Parallel edge identities are retained by distributivity.

Write $x=x_*+y,\ y\in C$. On this space multiply the signed
matching contributions by
$$
               [y\in K](-1)^{Q(x_*+y)}.                        \tag{7}
$$
Off $K$ they disappear, and on $K$ each selected matching
has positive sign after correction, even with the additions.
Use coordinates $C=K\oplus U$. On $U$ expand the delta at
zero as the uniform sum of its $2^h$ characters. On $K$,
by pairing off coordinates with polar pairing one and clearing
their pairings with the other coordinates, the phase becomes
an affine function plus $r/2$ products on disjoint coordinate
pairs. Each product contributes four characters by
$$
 (-1)^{ab}=(1+(-1)^a+(-1)^b-(-1)^{a+b})/2.
$$
They are all distinct with nonzero coefficients. Multiplication by
an affine sign shifts the support and possibly reverses signs.
This gives exactly $2^{h+r}$ characters by orthogonality.
Extend each functional from $C$ to the edge space, restore the
constant from $x_*$, and negate the indicated edge weights.
Each evaluation is one Pfaffian. The common denominator is
$2^{h+r/2}$. Exact skew elimination and polynomial bit lengths
follow as in [Split pairs, Theorem 2](../../joint-contraction/paper/split-pairs.md).
The proof concerns this prescribed function on the entire parity
space. Other extensions need only agree on perfect matchings.
$\square$

This is a simultaneous filter and sign correction. On the full
cycle space the phase may have a different rank. Imposing the
discarded tests first in the algebra avoids paying for products
which disappear on $K$. For example a supplied choice with
$h+r=O(n/(\log n)^{3/5})$ suffices independently of the
number of messages and without a contraction hypothesis.

## 5. Why varying the retained rows and vertex orders can still fail

Here we use the unmodified chord formula (6). We give a direct
binary rank calculation so no surface classification is needed.
On a connected component of $G$ let $\tau$ pair edge ends
and $\rho$ rotate ends at each vertex in their chosen order.
Let $f$ be the number of cycles of $\rho\tau$. With $m$
edges and $v$ vertices the rank on its entire cycle space is
$$
                         m-v+2-f.                               \tag{8}
$$

To see this, for $z\in C$ assign to an end $i$ the bit
$p_i$ given by the sum of $z$ on earlier ends at its vertex.
The sum at each vertex is zero, so $p_{\rho i}=p_i+z_{e(i)}$
even across the wrap. The number modulo two of selected chords
crossing edge $e=\{i,j\}$ is $p_i+p_j+z_e$, by counting
the ends strictly between its two ends. This vector annihilates
$C$ exactly when it is a vertex coboundary, say
$a_{v(i)}+a_{v(j)}$, by row-space duality. Equivalently
$b_i=p_i+a_{v(i)}$ satisfies
$b_{\rho i}=b_{\tau i}$, so it is constant on cycles of
$\rho\tau$. Conversely every such labeling gives
$z_e=b_i+b_{\tau i}$ and the vertex sums telescope. The only
labelings yielding zero are constant on the connected component.
Thus the radical has dimension $f-1$, proving (8). For several
components add the ranks. Vertex reordering does not affect
this argument.

**Theorem 4.** On the same examples as Theorem 2, for every
admissible $D$ and every choice of vertex and port orders,
the basic correction (7) has $h+r\ge 9t/10$ for sufficiently
large $t$. In particular its Fourier support is exponential
even though individual signed evaluations take polynomial time.

**Proof.** Write $c$ for the number of original connected
components. A component with at most 100 vertices contains a
short cycle, so $c\le\sqrt t+2t/100$. Each edge in the original
graph requires exactly one of its two left rows and its right
row to be discarded. The number of discarded left copies at a
vertex is therefore either zero or one and is the same across
each component. If it is zero, discard all right rows on that
component of shore size $t_i$. The retained graph consists of
$t_i$ pairs joined by three parallel edges. Its cycle dimension
is $2t_i$, while imposing all rows gives $t_i+1$, so
$h_i=t_i-1$.

In the other case the retained graph is the original component,
and $h_i=0$. Every rotation cycle is a cyclically nonbacktracking
walk, since the vertices have degree three. Every such walk of
length at most 100 contains a simple cycle of length at most 100,
including possible digons. A particular simple cycle can occur
as a segment of at most two rotation cycles, since each oriented
edge end has a unique successor. Across these components the
total number of rotation cycles is therefore at most
$2\sqrt t+6t/100$, using disjointness of the end lists for
the longer ones. Apply (8) and sum over both types to obtain
$$
             h+r\ge t-c-2\sqrt t-6t/100\ge 9t/10
$$
eventually. On the original-graph components optional products
inside duplicated discarded rows do not weaken this argument:
on the even-parity triples at a vertex the polars of all three
pair products agree, and reversing two adjacent ports adds just
that pair product to (6). On the other components $h$ already
suffices. Thus even these optional changes are covered.
$\square$

The two estimates identify the **same** obstruction for two
specific procedures. Theorem 2 counts attainable states. Theorem 4
counts characters for a particular extension of an inverse sign.
It leaves open how cheaply one can correct signs **only on the
attainable matchings**, or sum the corresponding evaluations
jointly. In particular it is not a lower bound on the number
of arbitrary weighted Pfaffians for the scalar.

## 6. Restricting to actual matchings can save exponentially many terms

Here and below a matching sign correction concerns **coefficients**
for independent edge indeterminates. A single reweighting multiplies
each matching by the product of one fixed scalar per chosen edge.
Allow arbitrary complex scalars and an overall linear combination.
No restriction to sign flips or to the extension in (7) is needed.

**Theorem 5.** There are connected cubic bipartite graphs on
$7k+7k$ vertices, $k\ge2$, for which (6) has rank at least
$2k$ on the cycle space for every order, yet one signed
determinant suffices for the full matching polynomial. They give
triangle inputs by repeating one shore, using the original graph
as retained graph.

**Proof.** Take the seven-by-seven graph with neighbours
$i,i+1,i+3\bmod 7$. Every perfect matching permutation is even.
Here is a finite proof by enumeration. For each unused-column
set $S$ take the row $i=7-|S|$ and sum over available
neighbours $j\in S$, removing $j$ and interchanging the
even and odd counts if $|\{a\in S:a<j\}|$ is odd. Start with
$(1,0)$ at the empty set. For the first choices $0,1,3$
the three contributions are $(8,0),(8,0),(8,0)$. This is
also checked by direct permutation enumeration in the replay.

Take $k$ copies, replacing the edge from left 0 to right 0 of
each by an edge to right 0 of the next copy in a cycle. These
graphs are connected since even after deletion each block has
the spanning cycle of shifts 1 and 3. Balance of the two shores
in each block forces either no new edges or all of them. In the
first case the permutation is even. In the second its sign is
$(-1)^{k-1}$, since it permutes the $k$ target columns of
the restored distinguished edges cyclically. Multiply one new
edge weight by that sign and take the determinant. This works
coefficientwise and gives $16^k+8^k$ at unit activities.

For the rank, restrict the cycle space to the direct sum of the
cycle spaces inside the deleted blocks. Their polar cross terms
are zero by the earlier-end calculation proving (8), since the
blocks share no vertices. Formula (8) still applies at degree
two, by exactly the same proof. A deleted block has 14 vertices
and 20 edges, with girth at least six because the six nonzero
ordered differences of $0,1,3$ modulo seven are distinct.
Hence $f\le\lfloor40/6\rfloor=6$ and the rank per block is at
least two. Restriction cannot increase rank. $\square$

## 7. An obstruction even on actual matchings

**Theorem 6.** There are connected simple cubic bipartite graphs
on $4k+4k$ vertices, $k\ge2$, for which a coefficientwise
conversion of signed to unsigned matching sums by a linear
combination of edge reweightings needs at least
$\lceil(3/2)^k\rceil$ terms. The same lower bound holds in
their duplicated triangle systems for **any** choice of discarded
rows, allowing reweightings to kill illegal matchings by cancellation.
This class includes arbitrary substitutions $X_e\mapsto w_e X_e$
in the matching Pfaffian with fixed endpoints. We allow changing
vertex orders, which only changes the overall Pfaffian sign and
individual edge orientations.

**Proof.** In each copy of the complete three-by-three bipartite
graph replace edge $00$ by the path $0_L,a_R,b_L,0_R$.
Add edges from $b_L$ to $a_R$ of the next copy cyclically.
This gives a connected simple cubic graph. First retain this graph.
Set the new inter-copy variables to zero. The remaining choices
are six independent matching states per copy. Each permutation
using 00 extends by the two outer path edges, every other one
by the middle edge. The determinant sign changes from the
three-by-three permutation sign by one transposition when 00
is used. A fixed negation of one outer edge absorbs that change.
Arrange each copy's six states in two lists, even and odd.
Every edge, including each outer edge, occurs equally often
in the two lists. This holds for the middle edge too, occurring
twice in each. Any local product of scalar edge reweightings
therefore has values $w=(a,b,c,d,e,f)$ satisfying
$$
                          abc=def .
$$
It remains true with zero weights. In the convention just
chosen the desired inverse sign is $s=(1,1,1,-1,-1,-1)$.

Apply the following **linear** map to the six-entry vectors.
$$
            M(w)=\begin{pmatrix}
             a&-d&0\\0&b&-e\\-f&0&c
            \end{pmatrix},\qquad \det M(w)=abc-def .
$$
Hence each local product gives rank at most two, whereas
$M(s)$ has determinant two and rank three. On all $6^k$
genuine matching choices a single term factors over the copies.
The required coefficient identity, after dividing by the
matching signs, expresses $s^{\otimes k}$ as a sum of these
products. Apply $M^{\otimes k}$ and use multiplicativity
of matrix rank on tensor products and subadditivity on sums.
Thus $3^k\le R\,2^k$ for $R$ terms.

The graph is connected, so the only other type in Theorem 4
retains two copies of each left row. Its matchings choose one
edge per original left vertex, freely. Absorb their fixed signs
in the weights. In each block let the two varying left vertices be
1 and 2 choosing between columns 1 and 2. Fix vertex 0 to
$a_R$ and $b_L$ to $0_R$. Now the required table on the
two varying choices is the two-by-two off-diagonal indicator.
Across the cut separating the two types of varying vertices
this has rank $2^k$ over all copies, and each reweighting
term has rank at most one. This proves the stronger bound
$R\ge2^k$ in the second case. $\square$

The family in Theorem 6 itself is easy by local summation.
It specifies exactly which uniform algebraic strategy fails,
not a lower bound for evaluating a scalar. The following
strengthening prevents an escape by first contracting *any*
small disjoint groups and listing their message vectors on the
original input.

**Corollary 7.** For every sufficiently large $t$ there is one
connected simple duplicated system on $n=39t$ variables with
at least $2^{t/4}$ actual messages for **every** partition into
parts of size at most $n^{3/4}$, requiring at least
$(3/2)^{2t}$ terms as in Theorem 6 for **every** admissible
discarded set.

**Proof.** Take the graph of Theorem 2 with the small-set range
enlarged to $2(39t)^{3/4}$, changing only a constant in the
union bound. We may require connectivity in that proof. After
conditioning on the planted matching, a disconnected graph has
a closed set of $j\le t/2$ planted pairs. Its probability is at
most $\sum_{1\le j\le t/2}\binom tj/\binom{2t}{2j}=o(1)$
since each summand is at most $1/\binom tj$.

Replace **each** edge $uv$ by a separate path-modified
three-by-three block of Theorem 6. Link $u_L$ to $a_R$
and $b_L$ to $v_R$. This makes a connected simple cubic
graph on $13t$ vertices per shore even if the base has parallel
edges. In a perfect matching either both links of a block are
used or neither is, by balance. Thus the used pairs trace a
perfect matching of the base. Inactive blocks have six internal
choices, active blocks have four (the three-by-three graph
minus 00). The new count is exactly
$$
                     P\,4^t6^{2t}.                             \tag{9}
$$
Fix one base matching and one choice in each active block.
The $2t$ inactive blocks give Theorem 6 verbatim for either
retained graph, with the other edges fixed. In the first case
one can order the fixed rows and columns last to see the constant
global sign. In the second case fix also the choices at the
original left vertices.

For the message bound allow the base matching to vary. Assign
each base edge to the part containing its **left** link in
the proposed partition. If two global matchings have identical
messages then their difference restricted to each part has
zero sum at every vertex. Subtracting the internal shore sums
of each block shows equality of the two link differences
within that part, taking absent links as zero. Thus the induced
base difference restricted to each induced part is a circulation
on the base graph. Each induced part has size at most
$(39t)^{3/4}$. Theorem 2 bounds the number of base matchings
per full message by $2^{t/10}$, proving the claim.
$\square$

This example also illustrates a way around both procedures:
contract the two-terminal blocks first, using (9). It leaves
the exact permanent of the base graph. The lower bound on the
number of terms assumes a coefficientwise formula on the original
edge variables. It does not apply to a scalar algorithm after
that summation.

## 8. An arbitrary discarded set and a single family of sign queries

There is a useful extension that needs no transposed exact cover.
Choose **any** subset $D$ of the rows, with no size constraint.
Call a variable exceptional if it does not occur exactly once in
$D$. Let $E$ be these variables, $G$ the multigraph on
the retained rows from the nonexceptional variables, and define
$B,F,C,K,h,r$ as in Section 4 using just those variables
and fixed orders. Put
$$
     a=\operatorname{rank}_{\mathbb Q} A_E,\quad
     d_E=a+\operatorname{rank}_{\mathbb Q}A_{\bar E}
                       -\operatorname{rank}_{\mathbb Q}A.
$$

**Theorem 8.** Given this choice and any target $b$, the exact
count has a polynomial-space algorithm of time exponent at most
$$
 O(\log(2+n))+d_E+\max\{|E|-a,h+r\}.                            \tag{10}
$$
With an oracle of time exponent $w$ replace $|E|-a$ in
the second term by $\min\{|E|-a,w\}$.
Each target on the nonexceptional graph uses a translate of a
common set of $2^{h+r}$ edge sign patterns, evaluated on a
principal submatrix. A rank test below determines exactly when
the character supports coincide. In particular the method
also handles a dense exceptional side when its effect is determined
by few binary coordinates and its local count is cheap.

**Proof.** Apply Theorem 1 with the two parts $E,\bar E$, using
zero-dimensional spaces for empty parts. This leaves at most
$2^{d_E}$ candidate messages, with separate targets $y,z$
on the two sides. For the exceptional preimage count enumerate
$|E|-a$ free bits in the rational system $A_E x=y$.
Alternatively enumerate all exceptional assignments directly
without message reconstruction, subtracting their contributions
and rejecting negative targets.

For the remaining graph, delete retained vertices of target
zero and incident edges. On the rest sum perfect matchings.
Reject unless the number of target ones on the retained rows
equals twice the number on the discarded rows. Every chosen
edge supplies one discarded hit, so the parity tests on $D$
then suffice, including target zeros. The reasoning works
even with isolated vertices, odd orders (return zero) and the
empty graph (empty Pfaffian one).

For clarity, keep the **full** matrices $B,F$, including the
coordinates now forced zero. Solve for a binary affine reference
$x_z$ with $Bx_z=z_{\bar D}, Fx_z=z_D$, rejecting inconsistency.
Do not require it to be a matching. Each matching in the
principal submatrix extends by zeros to $x_z+C$, and the
surviving ones lie in $x_z+K$. The crossing sign on such a
matching agrees with the original chord sign since deleted
vertices have no chosen endpoints.

Theorem 3 now applies to each message with the same dimensions,
which gives (10). As $d_E\le a\le |E|$, this never costs more
in the exponent than $|E|+h+r$ up to logarithmic work.
$\square$

**Exact cost of changing the reference.** Write $P$ for the
polar form and $R=\{k\in K:P(k,K)=0\}$. Choose a single linear
right inverse $z\mapsto x_z$ on the binary image of
$\binom BF$. A character $\ell$ of $C$ occurs in the
correction for $z$ precisely when
$$
          \ell|_R=Q|_R+P(x_z,\cdot)|_R .                       \tag{11}
$$
Indeed translation by a radical vector in the character sum
forces this equality. On $R$ the quadratic is linear, and
there are $2^{\dim C-\dim R}=2^{h+r}$ such characters, exactly
the support size already proved. Thus the supports are equal
or disjoint on $C$, even before restricting the evaluations
to the indicated principal submatrices. Their labels do not
depend on the choice of right inverse since its ambiguity is in
$K$. For targets varying over a binary affine subspace inside
the image, the number of distinct supports is $2^\delta$,
where $\delta$ is the rank of the linear map on its directions
$z\mapsto P(x_z,\cdot)|_R$. For a subset use its actual
number of labels, bounded by taking the affine span. Equality
of supports still leaves the minor summation and coefficients
to be evaluated.

## 9. Summing the principal minors together

We can avoid enumerating the exceptional messages altogether
in a different parametrization. Let $D$ be **any hitting set
of the columns**. One may always enlarge a proposed $D$ to
such a set. Put $B=A_{\bar D,*}$, $F=A_{D,*}$, retaining
**all** columns. A column has two, one or zero incidences in
$B$. Call these edges, singletons and free columns respectively.
Use $C=\ker B,\ K=\ker A,\ h=\dim C-\dim K$ over the binary
field. Order the retained rows and define a binary quadratic
$$
 Q(x)=\sum_{\text{crossing edges }e,f}x_ex_f+
       \sum_{\substack{e=(i,j),\ s\ {\rm singleton\ at}\ v\\i<v<j}}
                                      x_e x_s .                 \tag{12}
$$
Pairs of edges sharing endpoints can be ignored. We can also
add arbitrary pair products for variables sharing **any** row:
these vanish on the exact target. Write $r$ for the polar
rank on $K$ for this new quadratic, including any such additions.

**Theorem 9.** For every $b$, $Z(b)$ can be computed in
$2^{h+r}\operatorname{poly}(n)$ time and polynomial space,
allowing integer activities of polynomial bit length. This
requires no enumeration of which retained rows receive singletons.
The same support rule (11) holds with the new spaces and phase.

**Proof.** If $3\nmid |b|$ return zero. Solve $Ax_*=b$
modulo two, returning zero on inconsistency. Enforce the retained
rows exactly and impose $Fx=b_D$ by the characters in Theorem 3.
Extract degree $|b|/3$ in a variable $T$ marking **every**
chosen column once. These conditions suffice: every row receives
at least its target by parity and the sum of the hits is already
$3|x|=|b|$. In particular the optional pair products need
vanish only at the extracted degree.

For a character extended to all columns write $w_j$ for the
activity times $T$ and the corresponding edge sign. Keep only
retained rows with target one, in their original order. Suppress
columns touching a removed retained row. Put
$m_i=\sum_{s\ {\rm at}\ i} w_s$ for the singleton sum. If
the number of remaining rows is odd append one last dummy row
with $m_*=1$ and no incident ordinary edges. Take the Pfaffian
with upper entries
$$
           \sum_{e\ {\rm between}\ i,j} w_e + m_i m_j,
            \qquad i<j,                                       \tag{13}
$$
and multiply by $\prod_{j\ {\rm free}}(1+w_j)$.
For fixed selected ordinary edges the unmatched vertices are
paired by the second summands. Each ordinary edge crosses a
number of these pairs congruent to the number of unmatched
vertices strictly inside it. The dummy is last and never inside.
The sign between ordinary edges and these pairs is therefore
the second sum in (12), independent of the auxiliary pairing.
Among the auxiliary pairs themselves, summing the pairing signs
gives one: the skew matrix with all upper entries one has
Pfaffian one in every even order by first-row expansion and the
alternating sum of an odd number of ones. Expanding the singleton
sums now counts each permitted word with the sign (12) before
optional additions, including when no singleton is chosen.
This explicitly combines the principal submatrices into (13).

Finally use the character expansion of (7) for the full spaces
above, restoring the constants from $x_*$. It kills wrong
parities and corrects signs at the desired degree. All degrees
are at most $n$ by the expansion. Interpolate at $0,\ldots,n$
with polynomial bit lengths, streaming the signed evaluations.
The proof of (11) depends only on the spaces and quadratic,
so still applies. $\square$

A practical consequence is that keeping a row exact can save
one parity test but change the rank of (12). The two costs should
be optimized together. In particular, the method applies even
when the transposed system has no exact cover. It gives a
sufficient condition $h+r=O(n/(\log n)^{3/5})$ for the target
exponent. On the examples of Corollary 7, enlarging the type of
discarded set changes the permitted algebraic representation.
The earlier obstruction for prescribed edge substitutions in
the original matching graph does not automatically transfer.

## 10. Uniform obstruction for the combined character expansion

**Theorem 10.** Consider a connected cubic bipartite graph on
$t+t$ vertices with its left incidence rows duplicated. For
**any** hitting set $D$, orders and optional same-row products
of Theorem 9, let $u$ count original vertices with no retained
copy. Let $r_0$ be the minimum whole-cycle rank (8) on the
original graph over all port orders. Then
$$
 h\ge u-1,\qquad r\ge r_0-4u,\qquad
                       h+r\ge r_0/4-1.                         \tag{14}
$$
On the connected examples of Theorem 2 this gives $h+r=\Omega(t)$.
On the decorated examples of Corollary 7 with base shore size $t$
we have the stronger $h+r\ge3t-1$.

**Proof.** The full incidence rank over the binary field is
$2t-1$. Keeping two copies never increases the retained row
rank, so $h=\operatorname{rank}A-\operatorname{rank}B\ge u-1$
with ranks here taken modulo two. Within $K$, the original
cycle space, set all edges incident with any missing vertex to
zero. This costs at most $2u$ dimensions because the three
bits at each vertex sum to zero modulo two. On any surviving
edge there is exactly one retained copy of each endpoint by
the hitting-set condition. Thus (12) on this subspace has only
ordinary edge crossings.

Extend the order of the represented vertices to all vertices
arbitrarily. Relative to any port order, the difference between
the chord formula and (12) on surviving edges is a sum of local
pair products, including the optional products. Each vertex
has just three bits of even parity, so the polar of each local
pair product restricts to the same form there. Swapping two
adjacent ports toggles just that pair's crossing. Consequently
some full port order realizes the same **polar** on the
subspace. Restricting by codimension $2u$ loses at most
$4u$ rank by deleting rows and columns in an adapted basis.
This proves the first two bounds. For the third use
$h+r\ge u-1+\max(0,r_0-4u)$. For the sparse base examples
the count of rotation cycles in Theorem 4 gives
$r_0\ge t+2-2\sqrt t-6t/100$.

For the decorated graph there are $3t$ disjoint modified
three-by-three blocks. At least $3t-u$ have all vertices
represented. Restrict to the direct sum of their internal cycle
spaces. The polar has no cross terms by the end calculation
of (8), and each block contributes at least two. Indeed if a
block had zero polar, the phase would be affine on its matching
coset of the internal cycle space. That would realize the
inverse sign by one edge reweighting on its six perfect matchings,
contradicting the local determinant test in Theorem 6. Here
we may use the pure chord phase of the realizing port order.
Thus $h+r\ge u-1+2\max(0,3t-u)\ge3t-1$.
$\square$

This lower bound counts the nonzero terms of the chosen
correction on the full affine parity space. It does not assume
that many different values of the resulting Pfaffians are needed.

## 11. Exact replay

From the research directory run

    python -B experiments/triangle_kernel.py

The [script](../experiments/triangle_kernel.py) writes a
[record](../results/triangle_kernel.json) with source hashes.
It checks rational reconstruction, local affine refinement and
the retained tests against raw assignments. It compares weighted
character sums with direct counts, recomputes rotation ranks,
checks the seven-vertex permutations on each shore and the
six-state matrix obstruction, and uses a separate column-subset
dynamic program to evaluate (9). The finite verifier, unlike
the algorithms, may store tables. For (11) it compares all
targets of small systems, including inconsistent ones. For
(13) it uses signed radix extraction: magnitudes of coefficients
after correction are at most $2^n4^n$, strictly below half
the radix $2^{6n+3}$. This also checks free columns, the dummy
row and optional pair products. The asymptotic proofs above
are mathematical arguments, outside Lean.
