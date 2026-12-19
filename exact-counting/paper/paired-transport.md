# An exterior deformation with shared endpoints

We study exact counting in the setting of [Triangle kernel](triangle-kernel.md)
and [Paired requests](../../joint-contraction/paper/paired-requests.md). Here we change the
deformation itself. We retain the zero point of the original
contraction. Away from zero this construction does **not** evaluate
the ordinary affine Cauchy deformation. The distinction matters for
any reuse of its interpolation and cancellation arguments.

## 1. A joint transport law

Consider a bipartite Boolean tensor network with one slot on each
side of each edge. The two occurrences of a slot have the same
address. Use a common order on the slots. Let $a(S),b(J)$ be
the two side weights, each a product over the actual vertices,
where the named set indicates the positions with bit one.
They may include arbitrary weights, pinning and polynomial marks.
The required count is
$$
                   Z=\sum_S a(S)b(S).
$$
This includes the unsubdivided ternary exact-one network with
a three-copy equality on each variable. It also includes a general
signed CNF with equality on each variable. If two or more slots
share an endpoint we still use **one** tensor there.

Let $F(T),G(T)$ be square polynomial matrices on this common
slot set with value $I$ at zero. Allow unrelated partitions
into packets on the two sides. Define
$$
 \begin{split}
 D(T)&=\sum_{S,J,U} a(S)b(J)
             \det F[S,U]\det G[J,U]\\
     &=\sum_{S,J}a(S)b(J)\det W[S,J],
             \qquad W=FG^{\mathsf T}.                           \tag{1}
 \end{split}
$$
Rectangular determinants mean zero. All minors use the common
order even if a packet is split into several intervals. The
empty determinant is one.

**Proposition 1.** Identity (1) holds over every commutative
coefficient ring. It gives $D(0)=Z$ and sums the intermediate
occupancy $U$ without transmitting its individual bits. If
$a(S)=\det P[:,S]$ and $b(J)=\det Q[:,J]$, with $P,Q$
of the same row count, the entire expression is
$\det(PWQ^{\mathsf T})$.

**Proof.** Expand a determinant of a product by multilinearity.
Terms choosing any intermediate index twice vanish by alternation.
Group distinct choices by their image and sum over their orders.
This gives the two determinants on that image, proving both
statements. At zero only $S=U=J$ survives with unit coefficient.
The derivation is at the level of one shared intermediate set,
not two independent averages. $\square$

For example an exact-one row on each of several **consecutive**
blocks is the minor table of the matrix with a single row supported
on each block, with arbitrary singleton weights. An exact-one
constraint on the opposite shore may require a different ordering.
Expanding its minors in the common order then contributes the
sign of the induced permutation. In particular the product of
two such signed tables already gives the determinant instead
of the permanent at zero. We will keep these signs explicitly.

### Precision and the actual unmarked count

Use the polynomial kernel of the
[local source snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
on each packet,
$$
 C(T)=\prod_{q=-L}^{L-1}(T-q),\qquad
 F_{xy}=C(T)/((T+x-y)C'(0)).
$$
Here $L=2^a$, and we omit unused slots. Either side may also
use $I$. For $m$ slots the degree of (1) is at most
$2m(2L-1)$. At each $t\in[-L,L)\cap\mathbb Z$ substitution
of $t+2Lz$ gives integral two-adic coefficients. Indeed each
nonzero difference $t-q$ can be divided by its exact power of
two, and these powers over the complete residue grid account
for $v_2(C'(0))$. If the omitted factor is not $T-t$, its
missing power is covered by $2Lz$. Products, determinants and
sums keep this integrality. For integral $a,b$ the source
tapered Hermite lemma therefore applies with size parameter
$2m$, for $1\le u\le a,\ 2m\ge u$. With
$H=\lceil6m/u\rceil,\ i=v_2(t)<u$, the first $H(u-i)$
coefficients suffice at precision
$$
                     p+8HL/2^i+16m(a+1).
$$
If only one matrix varies, use the original parameter $m$.
For unweighted CNF on occurring variables $p=m+1$ suffices.
Alternatively use rational interpolation at distinct integers
with polynomial bit lengths for polynomial $L$. This transfers
the **recovery** step, without assuming the cost of evaluating
the new scalar at all the nodes.

## 2. A locality issue and a choice of two halves

Two ordinary packet shifts of the same valuation can undo
locality. In particular if $F=G$ with identical packets then
$W(t)$ is diagonal at every integer node, with the same surviving
positions on both sides. This restores the physical links on the
surviving slots. Taking the second transport to be the identity
avoids the effect. There is also a two-sided choice. Give both
sides the same packet partition and slot order and take
$$
                    F=F_L(T),\qquad G=F_{2L}(2T).
$$
The subscript specifies the half-size of the **normalizing grid**,
keeping the same original slots in both kernels. At every original
node $t$ the surviving links of $W(t)$ have
$x+t=y+2t$, hence $x-y=t$. Using the original grid also
for the second kernel would fail when $2t$ leaves that grid.
At $t+2Lz$ the second argument is $2t+4Lz$, with exactly
the integrality scale required by the larger grid. The combined
degree bound is $m(6L-2)$. Use size parameter $4m$ with
the original grid in the tapered lemma, or use the simpler
normalization below.

In fact one can use **the same numerator** on both sides. Put
$A=C(T)/C'(0)$. For $d=y-x$ even set
$G_{xy}=A/(T-d/2)$. For $d$ odd set $G_{xy}=0$.
This preserves $G(0)=I$, the node condition, and all
integrality and degree assertions of Section 1 with $2m$.
The parity mask is part of our new deformation. For
$i=v_2(t)$, the shared intermediate position has group label
equal to the **column** group at that position. Its link to the
first side is local at a hit because bit $i$ flips. Its
link to the second side is local because bit $i$ stays fixed
under a shift by $2t$. Thus the shared intermediate sum can
also be carried out with the two matrices separate.

## 3. Making the sign communication explicit

There is a useful choice of edge order for **all** active nodes
simultaneously: first packet, then increasing address. Each packet
involves at most two groups at the active coordinate. At the
constant term the two partial shifts are increasing, so every
nonzero minor is a product of entries with positive permutation
sign. At higher orders, simply moving selected rows and columns
into group order would be invalid. For example on four consecutive
slots with alternating groups, grouping the two row lists has
sign exponent $s_1s_2$, where $s_i$ denotes occupancy
(start numbering at zero). The column list need not have the
same sign.

An alternative, which works for arbitrary slots and arbitrary
Boolean input predicates, is to use **two copies of the minor**
$$
            D_2(T)=\sum_{S,J} a(S)b(J)\det W[S,J]^2.             \tag{2}
$$
This retains $Z$ at zero and costs at most another factor two
in the size parameter of the tapered lemma. Both copies have
the same boundary occupations, but are allowed different
intermediate sets. In particular squaring the answer would
give a different operation.

**Theorem 2.** At every active disc, (2) has a contraction with
two binary subset messages per ordered crossing channel of $W$.
The selected modes in the two messages need not coincide. There
are **no signs depending jointly on uncommunicated private bits
of different groups**. In the two-sided same-numerator version
of Section 2, put $D=L/2^i$, and let $P$ be the working
precision. The total number of message tuples needed is at most
$$
                    \exp(O(\sqrt{Pm/D})).
$$
For the one-sided choice $W=F$ this estimate holds as well.

**Proof.** First decompose $W=W_0+UV^{\mathsf T}$, with
$W_0$ block diagonal by groups. Every column pair of $U,V$
has one row group $g$ and one different column group $h$.
The column of $U$ is divisible by $2^w$ for a specified
positive weight $w$. To obtain the decomposition for $F$
use crossing column tiles $y=y_0+2^{i+1}j$. Their group
is constant. At a crossing $v_2(t+x-y_0)\le i$. Expanding
$A/(T+x-y_0-2^{i+1}j)$ geometrically gives weight $b+1$
for degree $b$, with the divisibility on the row factor.
All manipulations are coefficientwise integral after taking out
the known denominator powers and using the units in the formal
series ring. The term $A$ is divisible by $2^{a+1}$.
For the masked $G$, use the same tiles but only same-parity
rows. A crossing has bit $i$ different, hence
$v_2(x-y_0)\le i$. For $i=0$ there is no such same-parity
crossing. Otherwise $v_2(t+(x-y_0)/2)\le i-1$, and
the geometric step is $2^i$, again giving at least $b+1$.
The same argument with step $2^{i+1}$ applies to the enlarged
grid version using $2t+x-y_0$. Each weight occurs $O(m/D)$
times for $O(m/L)$ packets. These counts include both directions.

In $FG^{\mathsf T}$ the product of the two crossing blocks
is local: an intermediate slot has at most one **other** group
in its packet. The product of two local blocks is local too.
Each remaining term has one crossing factor, and multiplication
by the local factor on the other side preserves its separation
and divisibility. Transfer any column divisibility to the row
side before naming $U,V$. This proves the required decomposition.

For one determinant select a subset $H$ of mode indices and
use
$$
 \det W[S,J]=\sum_H
 \det\begin{pmatrix}W_0[S,J]&U[S,H]\\
                     -V[J,H]^{\mathsf T}&0\end{pmatrix}.        \tag{3}
$$
Indeed bordering by all modes with identity in the bottom
right gives the original determinant by elimination. Expand
in the diagonal identity entries, deleting the same positions
in both lists, hence incurring no cofactor sign. A mode is
used at most once. In each remaining matrix place its auxiliary
column at $g$ and its auxiliary row at $h$. This makes
the matrix block diagonal after sorting by group. Discard
rectangular local blocks, since there is then no contributing
permutation.

In each copy use stable sorting on both lists. Between original
rows the permutation sign is a function of $S$ alone and
is identical in the two copies. The same holds for $J$, so
these signs cancel. Auxiliary-auxiliary signs depend only on
the mode lists. An original row in group $j$ crosses the
auxiliary rows sorted into groups $<j$, so its sign needs
only their counts. Columns work identically. Order modes
first by ordered group pair, then by any fixed order within
a pair. The auxiliary signs are then computable from the
counts by pair alone. Guess these counts and the weight totals
by ordered pair and copy, check the profile locally and encode
the subsets in that profile. Its guess cost is
$O(r^2\log(2+mP))$ bits for $r$ groups. This proves sign
locality including when the two mode sets differ.

The determinant of each selected matrix has divisibility at
least the **sum** of its selected weights by column factoring.
Use the combined budget $<P$. For any $\theta>0$ the
logarithm of the number of tuples is at most
$\theta P+O(m/D)\sum_{w\ge1}\log(1+e^{-\theta w})
 \le\theta P+O(m/(D\theta))$. Optimize $\theta$.
At polynomial precision counting, ranking and unranking use
the binary take-or-skip recurrence by size and weight.
Generate a group entry by streaming its original edge bits
and evaluating the two local determinants for each assignment.
Only its own tensors are evaluated. This costs polynomial
space and $2^{O(m/r)}\operatorname{poly}(m,L,P)$ time for
the usual balanced packing and polynomial-size parameters.
The determinants can be computed over the residue ring without
unit pivots, for example by the division-free recursion below.
For a block $\left(\begin{smallmatrix}a&b\\c&D'\end{smallmatrix}\right)$
use
$$
 \det(I-zM)=\det(I-zD')
  \left(1-za-z^2 b\sum_{j\ge0}z^j(D')^jc\right)
$$
truncated to the block size and recover the determinant from
the top coefficient. Recurse on a single smaller block each
time. $\square$

At the usual budget $P=O(mD/u)$ this still gives an
$O(m/\sqrt u)$ bound on message bits. Subset rather than
multiset counting changes the constant, not this power.
The following sections keep the local determinant sums instead
of treating the resulting messages as arbitrary predicates.

## 4. Exact aggregation through one shared endpoint

Consider (2) with a product of unary weights on the $J$ side.
For fixed $S$ and diagonal $Y=\operatorname{diag}(y_j)$,
$$
 \sum_J\det W[S,J]^2 \prod_{j\in J}y_j
   =\det (WYW^{\mathsf T})[S,S].                               \tag{4}
$$
Together with unary weights on $S$ this gives a single
$\det(I+XWYW^{\mathsf T})$. A more general identity uses the
skew matrix
$$
             K=\begin{pmatrix}0&W\\-W^{\mathsf T}&0\end{pmatrix}.
$$
The principal minor on the union $I=S\sqcup J$ equals
$\det W[S,J]^2$, with zero for unequal sizes. Consequently
**both sides** can be kept in a single generating determinant
$$
              \det(I+\operatorname{diag}(z)K)
       =\sum_{S,J}\det W[S,J]^2 z_S z_{m+J}.                     \tag{5}
$$
Expand along the diagonal identity entries. At the original
point, (5) is exactly $\prod_i(1+z_i z_{m+i})$.
Full local SAT truth tables can be applied by a linear functional
per vertex on the corresponding variables. This explains what
is left after combining all intermediate sets.

For one pair of terminals and otherwise unary weights, summing
the four possibilities directly requires only four determinants.
For many pairs we need to control the interactions of these choices.

### The two layers of each port

Use the exterior algebra on the ordered pairs $p_i,q_i$,
one pair per index of (5), and write $e_i=p_iq_i$.
The $e_i$ commute and square to zero. For a normalized table
$f_v$ with $f_v(\varnothing)=1$ put
$$
              H_v=\sum_{A\subseteq v} f_v(A)e_A .
$$
Here ports at a vertex are the actual distinct indices on
its shore. For any matrix $K$,
$$
      [\mathrm{top}]\
       \exp\left(\sum K_{ij}p_i q_j\right)\prod_v H_v
             =\sum_I\det K[I,I]\prod_v f_v(v\setminus I).        \tag{6}
$$
Indeed the coefficient on the paired subset $I$ in the
exponential is the determinant, as seen by putting the $p$'s
and $q$'s in separate lists and then restoring paired order.
The two sorting signs cancel. Multiplication by the remaining
pairs has positive sign. The exponential of a two-form means
the product over its individual monomials of one plus that
monomial, so this formula does not require division by small
integers. One can swap the convention between selected and
unselected by complementing the table. If normalization is
inconvenient use the polynomial form of (6) directly.

For degree at most three the exact multiplicative decomposition is
$$
 H_v=\prod_i(1+l_i e_i)
      \prod_{i<j}(1+c_{ij}e_i e_j)
                (1+d_v e_1e_2e_3),                            \tag{7}
$$
where $l_i=f_v(i)$, $c_{ij}=f_v(ij)-l_i l_j$ and
$d_v=f_v(123)-l_1l_2l_3-\sum_{i<j}c_{ij}l_k$, with $k$
the remaining index. Use just the available factors at smaller
arities. Products of two non-unary corrections at a vertex
vanish. This is an exact test of what one may absorb into the
unary part. For precision one may choose a nonzero table entry
by local bit exchanges at the original network **before**
constructing the deformation, or use a formal variable in
place of the constant entry and interpolate after clearing
the local normalization. The formulas below use unit constants.

### An exact resummation by rank-two updates

Let $K_0=K+\operatorname{diag}(l)$, and put an ordinary
edge between paired indices $i,j$ for each quadratic
correction of weight $c_{ij}$. For a subset $U$ of indices
let $w(U)$ be the sum of products over exact covers of $U$
by disjoint correction edges and triples. By (6) and (7) the
answer is
$$
                  \sum_U w(U)\det K_0[U^c,U^c].                 \tag{8}
$$
Suppose an ordinary correction edge $ij$ has **no return path**
from $j$ to $i$ or from $i$ to $j$ in the following
sense: after removing the two directed copies of that edge,
there is no undirected path between them in the support of the
off-diagonal entries of $K_0$ and all the other ordinary
correction edges. Also assume both corresponding entries were
zero. Then one may absorb it by setting
$K_{0,ij}=c_{ij}$, $K_{0,ji}=-1$ and dropping the correction
edge. Indeed in every complement minor using one new entry
the permutation has to use the reverse immediately, contributing
$+c_{ij}$. This works simultaneously for all bridges of this
kind, including adjacent edges. A triple correction still
occupies its three indices in full.

For general supports longer directed cycles and parallel entries
can interfere. We now remove this restriction
using signs. Assign each candidate edge $ij$ an independent
sign $\sigma_e$ multiplying both new entries, **adding**
them to the corresponding original entries. The mean over
the signs kills every use of just one new entry per edge.
A surviving edge is a transposition, excludes other edges
meeting either endpoint, and supplies exactly $c_{ij}$.
This proves the resummation for arbitrary supports including
preexisting parallel entries. More importantly, independence
of all these signs can be very wasteful.

## 5. The cubic exact-one count as a projected determinant

Here is a way to absorb all triple corrections simultaneously.
Use $n$ exact-one rows and $n$ variables with the incidence
conditions of [Triangle kernel](triangle-kernel.md). Partition
the $m=3n$ ports into row triples and, separately, variable
triples. The following construction is at full integer precision.

Use $P$ for the $n$-by-$m$ row incidence on ports, and
$R$ for the permutation matrix of one directed three-cycle on
the ports of **each variable**. We use the convention that row
$i$ of $R$ points to column $\rho(i)$. Let $Z$ be
diagonal with formal entries $z_i$. With any one-sided
matrix $W=W(T)$ of Section 1 set
$$
      \Phi(T,z)=\det(PW Z R Z^{-1} W^{\mathsf T}P^{\mathsf T}).
                                                                    \tag{9}
$$
Every matrix here keeps the actual port identifications. In
particular $P$ sums all ports reading the same row.

**Theorem 3.** The constant Laurent coefficient in all $z_i$
of (9) is
$$
                \sum_{J:\rho(J)=J}\det(PW[:,J])^2,               \tag{10}
$$
where $J$ has $n$ elements and $PW[:,J]$ means the
selected columns of $PW$. At zero this is the exact answer.
One can replace every $z_i$ by an independent sign and take
the mean, or use only two signs per variable. A variable weight
can be inserted on one of its three arcs. As a polynomial of $T$
the degree is at most $2n(2L-1)$ with integral local expansions
and the recovery guarantee of Section 1 at size $2n$.

**Proof.** Write $U=PW$. Expanding by minors as in (1) gives
$$
 \Phi=\sum_{|J|=n} \det U[:,J]\det U[:,\rho(J)]\,
            \epsilon_\rho(J) \prod_{j\in J}z_j/z_{\rho(j)},       \tag{11}
$$
where $\epsilon_\rho(J)$ is the sorting sign of the ordered
image. Exponents belong to $\{-1,0,1\}$. Vanishing exponents
force an invariant set, so the sign is positive by the evenness
of every three-cycle. Each variable has zero total exponent,
hence one of its three signs can be fixed. At zero $U=P$.
Its squared minor is one exactly for one port per row. An
invariant set selects either all or none of each variable,
so the surviving sets are exactly the required assignments,
with no permutation multiplicity. Weighting one arc per cycle
has the claimed effect. The polynomial bounds follow directly
from (11). $\square$

In general (10) is a **different** deformation from (2). It
combines the row choices before squaring, including mixed terms
between transversals. It needs just a single $n$-square
determinant per sign choice at **every** shift. For example
with $W=I$, the matrix can be drawn directly on the $n$
rows. Each variable contributes a directed triangle among the
three incident rows. Cover the rows by a permutation of arcs.
A mixed cycle can use only part of a triangle and can pass
through many different triangles. The sign filter removes
all these partial uses together.

### Exactly which signs matter at the original point?

Let $H$ be the row-variable incidence graph with $c$
components, with port set the edges. For a term of (11) at
zero put $d=J\triangle\rho(J)$. Both sets must select
one port at every row, and they have equal sizes at every
variable. Thus $d$ is an even subgraph of $H$, of dimension
$3n-2n+c=n+c$ for the space of all such subgraphs. It
suffices to vary signs only on edges outside a spanning forest.
An even subset of a forest is empty, proving the claim.
This bound includes all mixed cycles and is independent of the
relative port and triangle orders.

For a general $W$, the row condition applies at the components
of its support, not at each original row. More precisely make
a bipartite graph with left vertices the components of the
support graph of $U$ (rows against ports) and right vertices
the variables, with the original ports as edges. Ignore isolated
vertices. In a nonzero minor every component supplies exactly
as many selected ports as it has rows. Hence the same forest
argument holds with this contracted graph, including parallel
edges. Merging components can increase the number of signs.

## 6. What a change of triangle directions does

At zero introduce **one** variable $y_v$ for each triangle
instead of the three port signs. Give the three arcs powers
$y_v,y_v,y_v^{-2}$ in their cyclic order. Averaging over cube
roots of unity selects exactly occupancies zero and three.
An alternative that uses only ordinary unit signs is useful
for understanding the amount of information. Assign bits to
the ports, with parity differences on the three arcs as in (9).
For a given partial triangle with a unique chosen arc or a unique
missing arc, the resulting character names the pair of ports at
the ends of that arc. Knowing this pair determines which of the
three arcs is exceptional. This leaves a single choice of whether
one or two arcs were chosen.

**Theorem 4 (exact coefficient of one sign character).** At
$T=0$, fix a nonempty even port set $d$. It is a union of
vertex-disjoint incidence cycles. At a visited variable $v$,
the two ports on the cycle are joined by a unique directed
triangle arc, say from row $i$ to row $j$. Orient the incidence
cycle through $v$ from $i$ to $j$ for the one-arc choice.
For the reverse direction take the complementary two-arc path
through the third row. Sum over the two directions on each
cycle. Discard any choice whose additional third rows repeat
or meet a visited row. Remove the visited rows, these additional
rows, and the visited variables. The Fourier coefficient of
$\prod_{e\in d} z_e$ on signs equals the sum of the exact
cover counts of the remaining rows by **whole remaining triples**,
with sign per choice
$$
                 (-1)^{v(d)+b-c(d)}.                           \tag{12}
$$
Here $v(d)$ counts visited variables, $b$ counts two-arc
choices and $c(d)$ counts cycles of $d$. A remaining triple
touching a removed row cannot be used. Unit activities are
assumed for this statement.

**Proof.** For a specified pair there are exactly two subsets of
the arcs with the indicated boundary, namely the direct arc and
the complementary path. Each visited row has one incoming and
one outgoing arc in a permutation and its two boundary ports
are different. It therefore connects these paths coherently
into directed cycles. Internal vertices of complementary paths
use both their incoming and outgoing capacity. The disjointness
tests are necessary and sufficient. The remaining occupied
triangles must be whole and use only remaining rows. Mixed
cycles have combined length $v(d)+b$ and count $c(d)$.
Each whole triangle has positive permutation sign. This proves
(12) including cycles of two parallel steps on the row graph.
$\square$

In particular when $3\mid n$ a nonzero contribution needs
$v(d)+b\equiv0\bmod3$. This can remove both orientations
of a single cycle at once. It can also leave contributions
with opposite signs, and the formula retains their actual
completion counts.

## 7. On duplicated inputs the surviving signs have a positive square

Take the duplicated-left system of [Triangle kernel, Theorem 2](triangle-kernel.md).
Let $B$ be the underlying bipartite graph on $t+t$ vertices
with three edges at each vertex. Write $P_B$ for its number of
perfect matchings including edge identities. Orient every variable
from its first left copy to its second left copy, then to the
right vertex and back to the first left copy. Use the same sign
at the two left ports (set both to one), and a sign $s_e$
at the right port. At $T=0$, ordering the rows by the three
types, (9) becomes
$$
 \det\begin{pmatrix}
       0&3I&0\\ 0&0&A(s)\\ A(s)^{\mathsf T}&0&0
      \end{pmatrix}=3^t\det A(s)^2,\qquad
 A(s)_{uv}=\sum_{e:uv}s_e .                                    \tag{13}
$$
Here **only the right signs are needed**, with a normalization by
$3^t$: the choices of the first arc have been summed without
requiring them to agree with the other two arcs. Because the
left rows were duplicated, that extra choice is free and costs
exactly three per row. Hence the mean of (13) divided by $3^t$
is the original count. The sign mean retains just pairs of equal
matchings by orthogonality. For arbitrary edge weights use
$\det A(s)\det A(sw)$ instead. Both statements follow also
by multiplying out the directed block permutation, whose sign
is positive.

For a sign character $D\subseteq E(B)$ write $a_D$ for its
coefficient in $\det A(s)^2$. If $D\ne\varnothing$ is a
union of disjoint cycles then
$$
            a_D=(-1)^{|D|/2-c(D)}\,2^{c(D)}
                          P_{B-V(D)} .                         \tag{14}
$$
All other nonempty coefficients vanish. Indeed the difference
of two matchings consists of these alternating cycles and
the remaining matching is common. Each cycle has two directions
of assignment to the two matchings. Their relative permutation
is a cycle of half the length, proving the sign even for digons.

**Theorem 5.** Suppose a weighted list of $R$ signings, with
arbitrary real or complex coefficients summing to one, reproduces
the mean on **every nonzero Fourier character occurring** in
(13). Then
$$
                               R\ge P_B.                        \tag{15}
$$
This condition also follows from exact recovery for all independent
activities on both matching copies. On the connected examples of
[Triangle kernel, Theorem 2 and Corollary 7](triangle-kernel.md),
$P_B$ is exponential even when every small group may be chosen
with full knowledge of the solutions.

**Proof.** For each matching $M$ form the length-$R$ row
$(\prod_{e\in M}s_e^{(j)})_j$ of a matrix $V$. Any two
different matchings have a difference $D$ with a nonzero
coefficient by (14), since the matchings themselves witness
a completion. Thus
$V\operatorname{diag}(\lambda)V^{\mathsf T}=I_{P_B}$.
Take ranks. For the independent-activities assertion compare
the coefficient of the specified ordered pair directly.
$\square$

It is important that (15) imposes separate cancellation.
For the unweighted answer, coefficients from different characters
can cancel one another. In fact there is a precise way to ask for
that weaker cancellation.

## 8. A shared-endpoint reduction that leaves only one sign table

Fix a palette of $b$ colors and give each edge a binary vector
$g_e\in\mathbb F_2^b$. Use the signs
$(-1)^{g_e\cdot x}$ for uniform $x\in\mathbb F_2^b$.
An optional fixed twist $\eta_e=\pm1$ multiplies these signs.
The signed average of the **square** equals
$$
 \sum_{y\in\mathbb F_2^b}
  \left(\sum_{M:\sum_{e\in M}g_e=y}
                   \operatorname{sgn}(M)\prod_{e\in M}\eta_e\right)^2.
                                                                    \tag{16}
$$
A sufficient and necessary scalar condition for exactness is
that the sum of (14) times $\prod_{e\in D}\eta_e$ over nonempty
zero-label differences is zero. We give a construction where
this holds by cancellation across different characters even
though (15) is exponential.

For example take the four-by-four graph with row lists
$023,130,201,312$, using zero-based indices. It has nine
perfect matchings. Negating entries $13,10,32$ gives determinant
$-3$. Its square is exactly nine without any sign averaging.

### Three ports sharing a choice

**Theorem 6.** Let $B$ be any connected bipartite cubic graph
on $t+t$ vertices with distinct edge identities. There is a
connected simple cubic graph $B'$ on $7t+7t$ vertices with
$$
         P_{B'}=9^t P_B,\qquad
         \det A_{B'}(\eta s)=3^t\det A_B(s)                      \tag{17}
$$
up to a single overall ordering sign in the second identity.
Here only the three links at each original left vertex carry
the variables $s_e$, and the internal twist $\eta$ is fixed.
If $P_B$ is obtained by a weighted average of $R$ signed
determinant squares, then the same $R$ evaluations suffice on
$B'$ with the inherited twist. In particular one evaluation
suffices for the iterated family starting with the four-by-four
example. For those connected instances, separate cancellation
as in (15) would require exponentially many evaluations.

**Proof.** Use the following seven-by-seven graph. In each row
a minus marks a negative entry, with a separate minus sign
for column zero.
$$
\begin{array}{c|rrr}
0&0&-6&2\\
1&1&-3&4\\
2&2&-5&1\\
3&3&-4&-0\\
4&4&-1&-5\\
5&5&-0&6\\
6&6&-2&-3
\end{array}
$$
Here $-0$ literally means weight minus one at column zero.
Delete row 0. Its three neighbours become the ports $0,6,2$.
For each original left vertex put in a separate copy of this
six-row seven-column block. The original right vertices become
new **rows**. Each edge joins its original right row to the
appropriate port in that copy. Internal columns of the block
have degree three when the links are included. The internal
graph is connected by inspection and the distinct ports avoid
parallel entries.

The following finite check can use all $7!$ permutations
or first-row expansion followed by the even/odd recurrence in
[Triangle kernel, Theorem 5](triangle-kernel.md). For distinguished
first choices $0,6,2$, the unsigned contributions are $9,9,9$,
and the signed contributions with the displayed first row are
$3,-3,-3$. Thus to obtain constant signed contributions $3$
set the link signs to $+,+,-$ respectively, before multiplying
by $s_e$. This accounts for the first-row cofactor sign.

Every matching uses exactly one of the three links per block,
since the six internal rows cover six columns. This gives the
first identity. For the second order columns by block, then
by their original local order. Order rows with external rows
first, then internal rows by block. For a fixed choice matching
external rows to blocks, permute those rows into block order.
The sign of this permutation is the base matching sign.
Interleaving the external rows into first positions costs a
fixed sign (in fact six swaps per crossed block). The remaining
signed products are exactly the three fixed-choice sums above.
This proves (17) as a polynomial in all exterior edge weights.
The identities apply at each replacement even if the inherited
edge weights already carry signs. At iteration $j$ from the
four-by-four example the shore size is $4\cdot7^j$ and
$$
             P=9^{\,1+4(7^j-1)/6}.
$$
Read the graph recursively with its replacement data. This
proves the separation. $\square$

More generally give each exterior link on the unsigned side
an activity $s_e^2$. Then the first identity holds with
$P_B$ weighted by those squares. No assumption that a single
determinant square computes that weighted base permanent was
used. The construction specifically preserves the unweighted
cancellation between *different* matchings inside each block.
It does not preserve independent indeterminates on every
internal edge.

### A local test for the three-port rule

The transfer is not universal. A six-row seven-column example
was chosen to pass an exact check. For any three-port block with
one more column than row and three distinct ports, write $p_i$
for its three unsigned completions and $d_i$ for its three
signed cofactors under any chosen internal signs. For a
single determinant-square transfer at unit scale, valid separately
for all three link choices, necessarily $d_i^2=p_i$.
In particular a single nonsquare $p_i$ rules this out. Even
allowing an arbitrary *common* nonzero scalar requires that the
nonzero $p_i$ have the same square class over the rationals.
This follows immediately by taking ratios. For example delete
row zero of the graph with lists $054,142,230,325,401,513$.
The full graph has 18 matchings and seven use column zero
at that row, by permutation enumeration. The other two counts
sum to 11, so they cannot both be seven times rational squares
(an integer of that class is divisible by seven).
The next test asks
whether cancellations can be propagated across larger interfaces
without requiring three individually correct squares.

## 9. Exponentially many equal-weight evaluations for the scalar itself

**Theorem 7.** For every $k\ge3$ not divisible by three there
is a connected simple cubic bipartite graph $B$ on $6k+6k$
vertices such that **any** representation of its unweighted
count by
$$
               P_B=\frac1R\sum_{j=1}^R\det A(s_j)^2,\qquad
                          s_j\in\{\pm1\}^{E(B)},                \tag{18}
$$
requires $2^k\mid R$. Repetitions, arbitrary correlations and
instance-dependent sign choices are allowed. In particular
any exact uniform binary sign space for this scalar needs at
least $k$ seed bits. This is a divisibility obstruction to
(18), with no separate-character or variable-weight requirement.

**Proof.** Form a six-port block. It has four internal rows
indexed by the vertices of the complete graph on four vertices
and six columns indexed by its edges. Incidence gives the
entries. The six columns each need one exterior edge.
Whenever two distinct columns are matched outside the block,
there are exactly **two** internal completions. Indeed deleting
the two edges of the four-vertex graph leaves a connected
unicyclic graph (a square or a triangle with a leaf). Match
the leaf if present to its unique edge, then choose either
direction on the cycle. This reasoning also gives the count
at every pair separately, even with shared exterior endpoints.

Take $k$ blocks and $2k$ exterior rows, two copies of each
$i\in\mathbb Z/k$. Each copy has one link to each of the
blocks $i,i+1,i+2$. The six incoming links at each block
are assigned bijectively to its ports. The graph is simple,
connected, bipartite and cubic. Let
$$
 N_k=[\prod_i X_i^2]\prod_i (X_i+X_{i+1}+X_{i+2})^2 .
$$
This counts the exterior choices hitting every block twice.
They are collision-free on the ports by construction. Hence
$$
                  P_B=2^k N_k .                                \tag{19}
$$
Modulo two squaring removes the cross terms. After replacing
$X_i^2$ by $X_i$ in the resulting even-exponent polynomial,
the coefficient is the binary determinant of $I+S+S^2$
for the cyclic shift $S$, since permutation signs disappear.
A kernel word has period three by subtracting successive equations.
For $3\nmid k$ it is constant and then zero. Thus $N_k$
is odd, giving $v_2(P_B)=k$.

For every signing the sum of the four internal rows in a
block vanishes modulo two. Adding three of these rows to the
fourth gives an even integer row. Doing so independently for
all blocks proves $2^k\mid\det A(s)$. Therefore the right
numerator in (18) is divisible by $2^{2k}$, which forces
$2^k\mid R$. The proof applies also to an integral sum of
products of two independently signed determinants divided by
a common integer $R$. For unrestricted rational weights it
bounds a denominator and not the number of terms. $\square$

### Exactly which exterior graphs have this behavior?

Replace the two copies of each row of the cyclic system by
two copies of each left vertex of **any** cubic bipartite
multigraph $H$ on $k+k$ vertices. Assign the incoming
links to distinct ports as before. With $a_{ij}$ the
multiplicities of $H$,
$$
           N(H)=[X_1^2\cdots X_k^2]\prod_i(\sum_j a_{ij}X_j)^2.
                                                                    \tag{20}
$$
All the divisibility conclusions hold when $H$ has odd
permanent. More precisely for arbitrary $H$ the required
denominator has valuation at least $k-v_2(N(H))$.
A graph with even one zero term in a proposed sign average
does not escape the argument. The statement concerns explicit
uniform averaging. It remains possible to sum very many signings
by an algebraic identity.

## 10. Joint elimination of the six-port blocks

The same family has a different cancellation at **full precision**.
Delete the six-port blocks using (19)–(20). Write $\mathcal F$
for the following subgraphs of $H$ with edge identities: take
a set of vertex-disjoint simple alternating cycles (including
digons), and one perfect matching on the remaining vertices.
Let $\ell(F)$ be the number of left vertices on cycles and
$c(F)$ the number of cycles. Then
$$
       N(H)=\sum_{F\in\mathcal F}2^{\ell(F)}
         =\sum_{M,M'}2^{\,|M\triangle M'|/2-c(M\triangle M')}.  \tag{21}
$$
Indeed the two copies of a row choose one edge each. Every
vertex receives degree two with multiplicity, so the components
are doubled single edges or cycles. At each left vertex of a
cycle there are two assignments to its labeled copies. A pair
of ordered perfect matchings on the same configuration gives
only two choices per **cycle**. This proves both equalities.
In particular the new sum is not in general $P_H^2$.

For the cyclic $H$ in Theorem 7, (20) can be evaluated in
polynomial time with a constant number of states. Process
$i=0,\ldots,k-1$ cyclically. Before processing row $i$ use
state $(a,b)\in\{0,1,2\}^2$, the contributions already made
to columns $i,i+1$ by the preceding two rows. The two choices
at $i$ give a triple of counts $x+y+z=2$. Require $a+x=2$,
$b+y\le2$, and move to $(b+y,z)$ with multiplicity
$2!/(x!y!z!)$. Add all weights of equal transitions to a
nine-by-nine matrix $T$. Then
$$
                      P_B=2^k\operatorname{tr}T^k .             \tag{22}
$$
A closed labeled choice sequence determines all states uniquely
from its last two choices, including across the origin. Conversely
the transitions certify the exact column sums. Thus the exponential
uniform-average obstruction and a polynomial-time full scalar
algorithm hold on the **same** connected family.

## 11. Returning the whole residual sum to the original cubic permanent

We analyze the actual scalar $N(H)$ after this elimination,
without fixing the mixed cycles. The following reduction uses
only unweighted cubic bipartite multigraphs, distinct parallel
edges allowed. Their six-port replacements are simple.

**Theorem 8.** Given $H$ with $k$ vertices per shore and
$2\le b\le k$, recover $P_H$ from at most
$2^{O(k\log(2+b)/b)}$ values $N(H_j)$ on graphs of shore
size $O(k\log(2+b))$. The reduction uses polynomial space and
polynomial work per query outside the oracle. It preserves
connectivity. Conversely (19) computes $N(H)$ by one cubic
permanent of linear size. Thus a $3/5$ algorithm for the full
residual sum would beat the square-root logarithm for the
cubic permanent, even with the logarithmic size overhead when
$b=\lceil(\log k)^{3/5}\rceil$.

**Proof.** Use an edge state $j=0,1,2$ counting how often
the two copies choose the edge. Incident states sum to two
at every vertex. At a left vertex the local weight is two
if the states are $1,1,0$ in some order and one otherwise.
Right weights are one. For a two-terminal replacement of an
edge use one free socket at an internal right and one at an
internal left. The two exterior states agree by balance of
the internal shores. Write $w=(A,B,C)$ for the three
conditional sums, including internal vertices but neither
original endpoint. A bare edge has $w=(1,1,1)$.
Serial replacement multiplies triples componentwise.
For parallel composition put two branches between a fresh
left and right vertex and give each one exterior socket.
The output triple is
$$
        \mathcal P(w,w')=(AC'+2BB'+CA',\
                              2(AB'+BA'),\ AA').
$$
Indeed at outside state zero the two branch states sum to
two and have multiplicity two only for $1,1$. At outside
state one the branch states sum to one and both choices
split the two left copies. At outside state two they both
vanish. All degrees are exactly three after attachment.
Let $D=\mathcal P(1,1)=(4,4,1)$, writing 1 for the bare
triple, and let $L(w)=\mathcal P(w,1)$.

Here is a short explicit catalog of distinct activities.
Use the ratios $x=B/A,\ y=C/A$. In these coordinates
$$
 L:(x,y)\longmapsto
    \left(\frac{2(1+x)}{1+2x+y},\frac1{1+2x+y}\right).
$$
For every digit append $D$ or $D^2$ in series **after**
applying $L$. These operations keep $x$ and divide $y$
by 4 or 16 respectively. They are injective on positive
pairs. To see that the two branches have disjoint ranges
it suffices to keep $1\le x\le 2,\ 0<y\le1$. The next
$x$ stays in that interval and $3\le1+2x+y\le6$.
The two next $y$-intervals are consequently disjoint.
Starting at the bare edge gives $2^s$ distinct pairs in
size $O(s)$, by peeling off the last digit.

For interpolation we need distinct **scalar** ratios
$\beta=B^2/(AC)$. For two triples with the same $\beta$
but different normalized pairs, their positive $x$'s differ.
Applying $L$ gives
$$
                 \beta'=\frac{4(1+x)^2}{1+2x+x^2/\beta}.
$$
At fixed $\beta>1$ this increases strictly with positive $x$
by differentiation. Every nonempty word has $\beta>1$.
Thus among the original triples and their $L$-images at
least $2^{s/2}$ distinct values occur: the ordered pair of
ratios distinguishes all words. This only costs a factor two
in the word length.

There is a subtlety here. In a batch the numbers of state-zero
and state-two edges need not be related. We remove this
difficulty by putting in the **same** gadget on the three
edges of each left vertex. On that vertex, either the pattern
is $2,0,0$ giving $A^2 C$, or it is $1,1,0$ giving
$AB^2=A^2 C\beta$, besides its original weight two.
Partition the left vertices into batches of at most $b$.
After division by the product of the local $A^2C$ factors,
each query is an evaluation of a polynomial of degree at most
the batch size in the corresponding $\beta$. The constant
term in all batch variables leaves no split vertices and
is precisely $P_H$. Use $s=\lceil2\log_2(b+1)\rceil$
and select $b+1$ distinct ratios. Ordinary product Lagrange
interpolation at zero now gives the claimed number and size
of queries. The gadget triples have polynomial bit length
by direct counting. Streaming the grid with a common denominator
per batch over the polynomial-size catalog keeps polynomial
bit lengths even in the final sum. $\square$

This reduction uses **only** the vertex activity of the split
pattern. The exterior links are neither made independent nor
restricted to a sparse set of their states.

## 12. A reduction in which every final scalar has the denominator obstruction

There is a way to impose the oddness condition of Section 9
on **every query**, independently of the parity of the input
count. We give the details because losing the oddness condition
would change what the reduction establishes.

**Theorem 9.** For signed 3-CNF of length $s$, on occurring
variables, and $2\le b\le s$, the entire count reduces to
$$
  2^{O(s\log(2+b)/b)}
  \quad\text{queries on graphs of shore size}\quad
                       O(s\log(2+b)).                           \tag{23}
$$
Each query is an unweighted permanent on a simple cubic bipartite
graph of the six-port form of Section 9, with $6k$ vertices
per shore, $v_2(P_B)=k$ and $2^k\mid\det A(s')$ for
**every** signing $s'$. The graphs can be connected. Space
and work outside the oracle per query are polynomial.
Equivalently one may query just the residual scalar (20) on
cubic bipartite multigraphs of odd permanent. Thus a full
$O(N/(\log N)^{3/5})$ time exponent on these residual inputs
gives
$$
      O\big(s\log\log s/(\log s)^{3/5}\big)                     \tag{24}
$$
for the original count. This is $o(s/\sqrt{\log s})$.
We do not have the premise of this implication.

### Step A. A signed cubic matching input

Use [Central truth, Steps 1–2](central-truth.md) to get the
parsimonious cubic exact-one system with $n=O(s)$ rows.
We include a direct signed matching construction. For each
variable use a six-cycle with three marked alternate edges.
One of its two matchings takes all marks and represents **zero**.
For each row use three parallel marked edges on a fresh vertex
pair. Pair each occurrence's two marks and require exclusive
or, so the row picks exactly one true occurrence.

To enforce exclusive or by summation, delete both marks of
the pair. Introduce four internal left and four internal right
vertices with signed matrix
$$
             \begin{pmatrix}
                  0&-1&-1&1\\
                  0&0&1&1\\
                  0&-1&1&-1\\
                  1&0&-1&-1
             \end{pmatrix}.                                    \tag{25}
$$
For mark $j=0,1$, connect its left endpoint to internal column
$j$ and internal row $j$ to its right endpoint, with unit
links. The permanent of the displayed matrix and the permanent
after deleting the first two rows and columns both vanish.
The two-by-two array of permanents after deleting one of the
first two rows and one of the first two columns is $2I$.
These six checks follow by direct permutation expansion.
Unequal numbers of row and column deletions are impossible.
This proves that after internal summation exactly one original
mark is simulated and its multiplier is two. Distinct parallel
marks use separate devices, including at shared row vertices.
Thus the signed count equals $2^{3n}Z$.

Make all degrees exactly three as follows. A vertex of degree
$d>3$ is replaced by $d$ same-shore vertices on a path
alternating with $d-1$ opposite-shore vertices. Give each
same-shore vertex one old incidence, preserving its weight.
Exactly one exterior incidence must be used, and either side
of its position has a unique internal matching. The two
shores remain balanced, and deficits to degree three agree.
Pair the deficient sockets arbitrarily by zero-weight edges.
All edge weights are now in $\{0,1,-1\}$. If connectivity
is needed, one can subdivide a chosen edge in every component
by a path of length three, putting the old weight on its first
edge and ones on the other two. Selection of the two outer
edges or just the middle is forced. Join the new free left
sockets cyclically to the new free right sockets of the next
component by zero-weight edges. This preserves the signed count
and linear size. The empty problem is handled directly.

### Step B. A common menu with two kinds of ratio

For an ordinary perfect matching the same two-terminal
replacement has a pair of signature entries (unused, used).
The bare edge is $(1,1)$. Serial composition multiplies entries.
Parallel composition between a fresh pair gives
$(a_1b_2+b_1a_2,a_1a_2)$ on two pairs $(a_i,b_i)$.
Track this pair **modulo two** in addition to the integer
triple of Theorem 8. Write
$U=(1,1), V=(0,1), W=(1,0)$. Parallel composition with a
bare edge sends $U\to V\to W\to U$. As in Section 11 let
$L$ be that operation. On triples its matrix and cube are
$$
 L=\begin{pmatrix}1&2&1\\2&2&0\\1&0&0\end{pmatrix},
 \qquad L^3=\begin{pmatrix}19&24&6\\24&28&6\\6&6&1\end{pmatrix}.
$$
Use $d=\lceil2\log_2(2b+2)\rceil$ digits. Starting at the
bare edge apply $L^3$ at every digit and optionally multiply
in series by **two** copies of $L^3(1)=(49,58,13)$.
All resulting gadgets have ordinary parity $U$.

The ratios $x=B/A,\ y=C/A$ stay in $1\le x\le3,\ 0<y\le1$.
One $L$ maps this to $1\le x\le2,\ 1/8\le y\le1/3$.
After three steps $1/6\le y\le1/3$. The optional multiplication
changes $x,y$ by factors $(58/49)^2,(13/49)^2$ respectively,
so $x\le2(58/49)^2<3$ and the two ranges of $y$ are disjoint.
These operations are injective since $L$ is invertible, and
we obtain $2^d$ distinct normalized pairs using $O(d)$
new vertices per gadget.

Include their $L^3$ images too. We need $b+1$ distinct
values of each of $y$ and $\beta=x^2/y$ in the resulting
menu. Write
$$
 (p,q,r)=(19+24x+6y,\ 24+28x+6y,\ 6+6x+y)=L^3(1,x,y).
$$
At fixed $y$, the ratio $r/p$ has derivative
$(-30+12y)/p^2\ne0$ in $x$. Thus the pair $y,r/p$
distinguishes every word, giving at least $2^{d/2}$
distinct values of $y$. At fixed $\beta$, substitute
$y=x^2/\beta$. For any proposed next ratio $z$, the
equation $q^2-zpr=0$ has degree at most four in $x$ and
is not identically zero: the constant term would require
$z=576/114$, while the leading term requires $z=36/6=6$.
Hence each pair $(\beta,q^2/(pr))$ comes from at most four
words. There are at least $2^{d/2}/2$ distinct values of
$\beta$. Use separate selections from this polynomial-size
menu for the two purposes.

### Step C. Two independent parameters on the same edge

Find a perfect matching of the unweighted cubic support by
augmenting paths, including zero-weight edges. It exists by
the degree sum on each shore. On reference edges start with
the fixed gadget $L(1)$ of ordinary parity $V$, and
elsewhere use $L^2(1)$ of parity $W$. Denote its positive
ratios by $x_e^0,y_e^0$. Split edges into batches of at
most $b$ by desired weight $w_e\in\{0,1,-1\}$ and reference
status. Independently split left vertices into batches of size
at most $b$. Write $i(e)$ for the edge batch and $j(e)$
for the batch of its left endpoint.

In series on each original edge put its fixed gadget, one
edge-batch gadget with ratios $x_i,y_i$, and one left-batch
gadget with ratios $X_j,Y_j$. This is **additive** size in
the two menu lengths. Each final cubic multigraph $H'$ has
odd permanent. Modulo two the two menu gadgets act by $U$,
and the fixed gadgets force exactly the reference matching.
Connectivity is preserved.

Query $N(H')$ using (19)–(20). Divide by the product of
the total unused entries $A$ on the original edges and one
factor $Y_j$ per original left vertex of batch $j$.
At a left vertex the state pattern $2,0,0$ now has weight
$y_e^0 y_i$ when edge $e$ is doubled. The pattern
$1,1,0$ on edges $e,f$ has weight
$$
         2(x_e^0 x_{i(e)})(x_f^0 x_{i(f)})\,X_j^2/Y_j.
$$
The two edge batches may be different. Thus for **fixed actual**
edge gadgets, interpolate the left-batch activities $X_j^2/Y_j$
to zero. Their degrees are at most the batch sizes, and the
constant term keeps exactly the doubled perfect matchings.
Only now is the answer a polynomial solely in the edge-batch
ratios $y_i$, with individual degrees at most the edge
batch sizes. Interpolate these to $w_e/y_e^0$, constant
within each edge batch. This recovers the signed answer in
Step A. Divide by $2^{3n}$ at the end. The coupling of $x_i$
and $y_i$ costs nothing because the first interpolation
eliminates all dependence on $x_i$.

The two batch lists have $O(s/b+1)$ members in total.
Use one product grid, multiplying the two sets of interpolation
weights for each point. There are $O(s)$ edges, so the total
size is $O(s\log(2+b))$. Integer menu entries have polynomial
bit length by direct counts. Common denominators over a level
can be obtained by multiplying the interpolation denominators
over the polynomial-size menus and raising to the maximum
number of batches and sites. Streaming the grid therefore uses
polynomial space and polynomial work per point. This proves
(23). Choose $b=\lceil\log_2(2+s)\rceil$ for (24).
$\square$

## 13. Replay and the remaining target

Run from the research directory with assertions enabled.

    python -B experiments/paired_transport.py

The [exact script](../experiments/paired_transport.py) writes a
[record](../results/paired_transport.json) with source hashes.

* The packet tests use rational Cauchy entries with odd
  denominators, checking common-subset summation, the two-speed
  mask, diagonal weights and stable group sorting of both copies.
* The directed-triangle test compares permutation terms with
  sign determinants and the orientation formula (12). A separate
  test checks the entire sign projection of (9) at three points,
  including a dense one.
* The three-port test enumerates the seven-row permutations and
  replaces all four left vertices of the four-by-four example
  simultaneously. The six-port test examines all 15 external
  pairs. The cyclic tests compare direct choices with (22),
  with (21) through seven sites and with full expanded
  permanents through five sites.
* The six cofactors of (25), two signed matching systems before
  and after degree repair, seven physical serial and parallel
  gadgets and the two interpolation parameters are checked
  separately. Interpolation uses exact two-copy flows at the
  original vertices and the evaluated gadget triples. The
  expanded query graphs are not exhaustively enumerated at this
  stage. The finite verifier uses subset tables. The asymptotic
  statements are mathematical proofs outside Lean.

The remaining scalar is especially concrete. Given a cubic
bipartite multigraph with multiplicity matrix $A$ invertible
modulo two, sum the coefficient
$$
        [X_1^2\cdots X_k^2]\prod_{i=1}^k(AX)_i^2
$$
at full precision. Its output has at most $1+2k\log_2 3$
bits rounded up. A uniform shortcut on this promise would
apply through Theorem 9. On these inputs a determinant-square
average at the expanded graph has the denominator obstruction
even after choosing signs for this one scalar. Formula (21)
keeps all the interactions but leaves arbitrary long cycles
and their common completions. The open issue is their
simultaneous evaluation when the nine-state cyclic ordering
is unavailable.
