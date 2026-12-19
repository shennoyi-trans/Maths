# A single positive four-regular sum after square cancellation

Consider a simple undirected four-regular graph $G$ on $d$
vertices. Define
$$
    P(G)=\sum_{S\subseteq V(G)}
        6807^{e(V\setminus S)}5043^{|\partial S|/2},             \tag{1}
$$
where $e(U)$ counts induced edges and $\partial S$ is the
edge cut. We count each subset once. There are no edge labels,
negative weights or unspecified parameters. All cuts have even
size by the degree sum identity.

**Theorem 1.** Given a formula on $n$ variables with $n$
three-literal clauses, three distinct variables per clause, and
three occurrences per variable, recover its complete solution
count deterministically from
$$
      2^{O(n\log(2+b)/b)}
$$
ordinary evaluations of (1), each on a connected simple
four-regular graph with $O(n\log(2+b))$ vertices, for
$2\le b\le n$. Space and time per query outside the oracle
are polynomial in $n$. All queries can have the same order.
In the reverse direction a single ordinary cubic SAT count on
$32d$ variables gives (1). Thus a polynomial-space algorithm
with time exponent $O(d/(\log d)^\alpha)$, for fixed positive
$\alpha$, yields exponent $O(n\log\log n/(\log n)^\alpha)$
on the cubic formulas. In particular $\alpha=3/5$ would
improve on the square-root logarithm.

This narrows the unresolved full scalar to a positive instance of
[Square feedback, (9)](../../joint-contraction/paper/square-feedback.md) with exactly **four**
ports on each remaining cycle, including two of each kind.
The proof below needs no group expansion theorem.

## 1. From the actual formula to a matrix problem

Give each edge a direction with two incoming and two outgoing
arcs at each vertex, using an Euler orientation. For
$$
               B=\begin{pmatrix}6807&123\\41&1\end{pmatrix}
$$
the sum of products of $B_{x_i x_j}$ on arcs $i\to j$
is (1), since the two directions across any cut have equal
counts. This also proves orientation independence. The signed
matrix $H$ of Square feedback is obtained by negating column
one. Each column index is used twice, so either matrix gives
the same weight on **each** word.

For the reverse reduction give each arc a shortest two-square
block. At each vertex of $G$ arrange the two exposed output
ends and the two exposed input ends in one alternating square.
Connect its four wires by the remaining chains, all gauged
signs positive. This realizes exactly that vertex as one cycle
in (3) of Square feedback. Every block has one negative internal
gauged sign, implemented by the actual swap after undoing the
two port signs. There are $2d$ blocks with 16 variables each.
The signs on the remaining cycles are one. This proves the
reverse claim, including normalization.

For the forward reduction start with a spin for each variable
and a spin for each clause. On an incidence use the table
$$
             1-[y=1][\text{literal is true at }x]
$$
with $x$ the variable and $y$ the clause. Add a perfect
matching from variables to clauses, with table $(-1)^y$
on every new edge. A cyclic choice linking successive components
is possible since each cubic component has the same number
of variables and clauses. Parallel edges are allowed here.
The spin sum now gives the desired count: summing a clause
spin gives one minus its all-false indicator. Orient by Euler
tour and transpose tables when reversed. There are $4n$
directed edges with a constant number of target tables. We
will simulate each table by a path in an otherwise unweighted
four-regular graph, removing all parallel edges in the process.

## 2. Exponentially many distinct ratios with linear size

A rooted graph here has one root with one incoming and one
outgoing arc, every other vertex having two of each. Its vector
$(X,Y)$ sums the products of $B$ with the root fixed to
zero or one respectively. Its ratio is $Y/X$.

Use two starting graphs on eight vertices. On the residues
modulo seven take all arcs of steps one and two. For $j=1,2$
subdivide the arc $0\to j$ once by the root. All graphs are
simple. The two respective vectors reduce modulo 101 to
$(4,44),(93,74)$, by the sum of 128 assignments per entry.
Their cross determinant is nonzero modulo 101. Write their
ordered rational ratios as $p<q$. Both lie in $(0,1)$
by comparing the two incident weights pointwise.

Join two disjoint rooted graphs at the other two vertices
of a fresh directed triangle, retaining the third vertex as
its new root. For child ratios $x,y$ the parent ratio is
$$
 f(x,y)=\frac{v+w(x+y)+xy}{u+v(x+y)+wxy},
 \quad u=6807^3,\quad v=6807\cdot5043,\quad w=5043.             \tag{2}
$$
Indeed the four possible weights of the directed triangle by
number of ones are $u,v,w,1$. Every joined root now has
degree four. This operation preserves simplicity.

**Lemma 2.** For every $k\ge0$ there are $2^k$ distinct
ratios using exactly $17+9k$ vertices per graph, with explicit
binary descriptions.

**Proof.** The partial derivative in $x$ has numerator
$$
 (uw-v^2)+(u-vw)y+(v-w^2)y^2
$$
over the square of the denominator of (2). The three integer
coefficients are positive and their sum is less than $u^2/4$.
The same holds with $x,y$ exchanged, and the image stays in
$(0,1)$. Start with $f(p,p)$. At each step choose $p$
or $q$ as the first input, the current ratio as the second.
The range of current values always has width less than $q-p$
by the derivative bound. If its endpoints are $l,h$, the two
new ranges are disjoint: $f(p,h)<f(q,l)$. To see this last
inequality, the derivative in the first argument is uniformly
at least $(uw-v^2)/(u+2v+w)^2$, while either derivative is
at most $D=(uw-v^2+u-vw+v-w^2)/u^2$. The former is greater
than $D/2$ by integer comparison. Inductively the current
width is at most $2D(q-p)<(q-p)/2$ after any nonempty
sequence. Hence increasing the first argument gains strictly
more than losing the interval width in the second. Within each
branch strict monotonicity preserves distinctness. The initial
triangle uses 17 vertices and each step adds nine. $\square$

All computations use the unnormalized integer pairs, of bit
length $O(k+1)$ by the edge and vertex counts. The ratios
can be extremely close as real numbers.

## 3. Three free positions suffice

Replace an oriented edge by a directed path of four edges,
identifying its three internal vertices with distinct fresh
roots with ratios $x,y,z$. The effective table divided by
the product of the three state-zero weights is
$$
       B D(x) B D(y) B D(z) B,\qquad D(x)=\operatorname{diag}(1,x).
                                                               \tag{3}
$$
Once the roots are identified all degrees are four. Distinct
paths have separate interiors. The graph is now simple even
when the original multigraph had parallel edges.

**Lemma 3.** For integral $s\ge1$, evaluating a homogeneous
degree $s$ polynomial in the four entries of (3) over a grid
of $s+1$ distinct ratios per coordinate determines that
polynomial over the rationals.

**Proof.** Each coordinate has degree at most $s$, so vanishing
on the grid implies a formal identity. The two outer factors
are invertible, since $\det B=1764$. For $Q=B D(y) B$
the remaining matrix has entries
$$
           Q_{00},\quad zQ_{01},\quad xQ_{10},\quad xzQ_{11}.
$$
Its cross ratio is the nonconstant rational function
$Q_{00}Q_{11}/(Q_{01}Q_{10})$, since subtracting one gives
$1764^2 y/(Q_{01}Q_{10})$ with nonzero constant denominator
term. Group the homogeneous monomials by their exponents of
$x,z$. Within one group consecutive distinct exponents of
the bottom-right entry produce distinct powers of the cross
ratio times a common nonzero rational function. A nonconstant
rational function takes infinitely many values, so these powers
are linearly independent over the rationals. All coefficients
vanish. $\square$

Group identical target tables in batches of at most $b$.
Use $k=\lceil\log_2(b+1)\rceil$ in every path, including
the final partial batches. The order of every graph is exactly
$2n+12n(17+9k)$. Holding everything else fixed, the
contraction is homogeneous of degree the batch size in its
shared matrix. By Lemma 3 solve the rational linear system
expressing evaluation at the target matrix as a combination
of grid evaluations. Undo the product of state-zero weights in (3)
for every edge. Multiply the batch weights, stream the tuples
of choices, and add their weighted ordinary counts. All
determinants, common denominators and partial sums have
polynomial bit length by the bounds in Lemma 2 and the
polynomial system dimensions. There are $O(n/b+1)$ batches
and at most $(b+1)^3$ choices per batch. Taking
$b=\lceil(\log n)^\alpha\rceil$ for large $n$ proves
Theorem 1. The small finite range may be counted directly.

## 4. One digit already contains the original constraint graph

Let $p_0=2269$, prime by trial division through 47. Since
$6807=3p_0$,
$$
 P(G)\equiv\sum_{I\text{ independent in }G}897^{|I|}
                                      \pmod {p_0}.              \tag{4}
$$
Indeed $I=V\setminus S$ has $4|I|$ boundary edges if
independent, and $5043^2\equiv897$.

**Theorem 4.** For every $h\ge1$ a formula as in Theorem 1
can be turned into a **single** connected simple four-regular
graph of order $O(nh)$ and a known unit $c$ such that
$$
                  P(G)\equiv c\,\#\Phi\bmod p_0^h.              \tag{5}
$$
The construction is deterministic and polynomial in $n,h$.
At $h=1$ at most $2182n$ vertices suffice. Thus the
one-digit running-time exponent transfers without an iterated
logarithm. Taking $h$ linear in $n$ would cost quadratic
order; Theorem 1 avoids this for the full answer.

**First digit.** In coordinates $(Y,X)^t$ the map attaching
one triangle with side ratio $a$ is, up to the side's unit
state-zero weight, the matrix
$$
       T(a)=\begin{pmatrix}w+a&v+wa\\v+wa&u+va\end{pmatrix}.
$$
The seed vectors modulo $p_0$, in $(X,Y)$ order, are
$(1926,869),(1926,1461)$. Their ratios are $143,1418$.
On nonzero residues the two maps are $1/x+1384,1/x+1614$.
Start at 143, discard zero before each step and take the union
of both images. The cardinalities including step zero are
$$
 1,2,4,8,16,32,64,126,247,471,863,1400,1940,2223,2269 .
$$
This certificate uses only modular inversion and set union.
Every final vector has unit $X$. Record a word per residue;
the size is $8+14\cdot9=134$.

**Lifting.** The first seed ratio $a$ equals 1783577 modulo
$p_0^2$. Direct powering gives
$$
 T(a)^{1135}\equiv
 \begin{pmatrix}4224682&2870285\\2870285&1136573\end{pmatrix}
                                                  \pmod {p_0^2}.
$$
Its projective action is translation at finite $x$ by
$p_0(1265+1361x-1265x^2)/2073$ modulo $p_0^2$.
The numerator has discriminant 868 modulo $p_0$, whose
1134th power is minus one. Hence at most $p_0-1$ repetitions
hit any second digit. Keep the pair of weights throughout;
intermediate ratios may be infinite. One bound on size at
two digits is $134+9\cdot1135(p_0-1)$.

Use the fixed side ratio $a_0$ obtained from the first seed
by the word 11000110000011, applied left to right, with 0 the
first side and 1 the second. It equals $421p_0\bmod p_0^2$.
Then $T(a_0)$ has a unit top left entry, upper right entry
$834p_0\bmod p_0^2$, and determinant
$1707p_0^2\bmod p_0^3$. Its image modulo $p_0$ on all
inputs with unit first coordinate is infinity. Both seed maps
are invertible modulo $p_0$ and generate a transitive action
on the projective line: the positive orbit from 143 contains
every finite point and infinity, and inverses are positive
powers. Find a path of at most $p_0$ steps from infinity to
the desired first digit by breadth-first search.

For target $z\bmod p_0^h,\ h>2$, follow $T(a_0)$ by that
path and enough translation steps to send 1 to $z\bmod p_0^2$.
Write the resulting matrix as
$F=\left(\begin{smallmatrix}A&B'\\C&D\end{smallmatrix}\right)$.
Its reduction has zero second column and $C$ a unit. Its
determinant has valuation exactly two. The column
$$
     (r,s)^t=p_0^{-2}(Dz-B',A-Cz)^t
$$
is integral locally at $p_0$: the columns lie on the target
line modulo $p_0^2$ by the determinant and the image of 1,
using that the first column has a unit lower entry. Moreover
$Cr+Ds=\det F/p_0^2$ is a unit, so $r$ is a unit.
If $s$ is a unit recurse on $r/s$ at $h-2$ digits.
Otherwise first apply the inverse seed matrix $T(a)^{-1}$
to the column, giving a unit lower coordinate by its nonzero
off-diagonal entry. Recurse on that finite ratio and append
one seed step. Thus we recover $(r,s)$ projectively through
$h-2$ digits, including the direction at infinity. For the
resulting primitive lift $(r',s')$, $Cr'+Ds'$ stays a
unit. The discrepancy from $z$ in the first coordinate of
$F(r',s')^t$ minus $z$ times the second is zero modulo
$p_0^h$, since both coefficients of this linear expression
are multiples of $p_0^2$. This uses actual representatives
of $F$ at precision $h$, with all known side weights
recomputed at that precision. Each level costs at most
$135+9(p_0+1135(p_0-1)+1)$ new vertices. This constant is
large. No precision-dependent search through all residues
modulo $p_0^h$ occurs.

**Edge synthesis.** For each of the four literal tables and two
sign tables including transposes from Section 1, write $R$
for the target. Put $i=1$ and use $j=2$ for the literal
table with its zero at 00, $j=1$ otherwise. Every entry of
$N=B^{-i}R B^{-j}$ is a unit modulo $p_0$ by the six
two-by-two checks. Choose a ratio $y$ so that $Q=B D(y)B$
has cross ratio $N_{00}N_{11}/(N_{01}N_{10})$.
Modulo $p_0$ this equation is
$$
                  1+5043/y=N_{00}N_{11}/(N_{01}N_{10}).
$$
Here one must handle the rank-one sign table separately since
its right hand side is one. For an invertible literal table
there is a nonzero solution with nonzero derivative, and
every entry of $Q$ is a unit. Lift one digit at a time by
substituting $y+p_0^j t$ and solving the resulting linear
equation in $t\bmod p_0$. For the sign table use instead the
reversed diagonal $\operatorname{diag}(0,1)$ in the middle.
The table is then an outer product with all entries units.
Synthesize this diagonal projectively by applying $T(a)^{-1}$
to infinity and appending $T(a)$ after synthesizing the
resulting finite ratio at precision $h$.

For either choice, choose the two outer ratios to scale row
one and column one of $Q$ so it equals $N$ up to a common
unit, by matching the first column and first row. The cross
ratio fixes the last entry. The path
$B^i D(x) B D(y) B D(z') B^j$ with the stated middle
convention therefore realizes $R$ up to a unit. The extra
vertex when $j=2$ uses ratio one. The product of the actual
unit multipliers, including all rooted state normalizations,
is $c$. Each path at one digit uses at most
$4\cdot134+9=545$ new vertices, so $2182n$
vertices suffice. All new vertices have degree four and the
simplicity argument of Section 3 still applies. This proves
Theorem 4. $\square$

### A much shorter two-digit certificate

The large powers above can be avoided. Use two possible initial
ratios modulo $p_0^2$: the first seed (1783577), or the image
of 1 by the special map $T(a_0)$ followed by the eleven seed
letters 10111111111 (2564113). Both are 143 modulo $p_0$.
For each, run fourteen steps forward at two digits, retaining
one word per finite image. Independently run fourteen steps
**backward** from 143 at one digit, keeping each word with a
finite trajectory. Join the two lists by matching the low digit.
Replay each joined word forward at two digits.

| start | distinct forward | backward words | joins | distinct final |
|---:|---:|---:|---:|---:|
| 1783577 | 16341 | 16354 | 117665 | 2269 |
| 2564113 | 16331 | 16354 | 117606 | 2269 |

Thus every lift of 143 occurs. To hit any finite two-digit value
take the fourteen-letter first-digit word ending at the desired
residue and pull the value back through that word. The result
is one of the lifts of 143 just certified. The two-digit base
cost is now $8+42\cdot9=386$ vertices. A further pair of
digits costs at most $135+(11+42+1)\cdot9=621$ vertices.
This also accounts for a possible extra step at infinity in the
recursion. A final rank-one table may require one more triangle
step outside the recursion.

### Batching without losing any digits of the oracle

One can replace the single-query size in (5) by
$O(n\log(2+b))$ at the query cost of Theorem 1 uniformly in
$h$, needing only $h$ digits of each oracle answer.
Fix a batch of $s\le b$ equal targets. Use the actual path
form in the proof of Theorem 4 with each diagonal normalized
at a fixed unit position. Put the other entry of each diagonal
equal to a free variable. Include the extra ratio-one diagonal
when needed. The desired path parameters exist modulo $p_0^h$
by the synthesis proof. The answer has individual degree at
most $s$ in these at most four coordinates. For any coordinate
choose physical normalized nodes $x_i\equiv i\bmod p_0^l$,
$0\le i\le s$, where $l$ is least with $p_0^l>s$.
For a reversed diagonal whose other coordinate is divisible by
$p_0$, first apply the inverse seed before synthesis, as in
the rank-one case. For a unit reversed coordinate use its
reciprocal. All node sizes are $O(l)$.

The matrix $(\binom{x_i}{j})_{0\le i,j\le s}$ is unit lower
triangular modulo $p_0$: expand $(1+X)^{x_i}$ and use
$(1+X)^{p_0^l}=1+X^{p_0^l}$ modulo the prime, approximating
local integers by nonnegative integers to $l+v_{p_0}(s!)$
digits for the factorial divisions. Its tensor powers are
invertible at the requested precision. Use the actual nodes
throughout, evaluating the binomial weights to the necessary
extra precision locally. The target coordinates can be lifted
arbitrarily beyond $h$, since the original dependence is
polynomial with integral coefficients. Undo state normalizations
by units and combine evaluations as in
[Joint digits, Theorem 4](../../joint-contraction/paper/joint-digits.md). No division by
$p_0$ occurs on the oracle values. This argument uses
$(s+1)^4$ queries per batch as an upper bound.

## 5. Three other prime directions on arbitrary graphs

Set $a=6807,\ b_*=5043$. For $1\le h\le d$ the **final**
sum on any connected simple four-regular graph admits the
following simultaneous reductions.

* Modulo $3^{2h}$ keep only the terms with $|I|<h$,
  $I=V\setminus S$. Indeed $e(I)+|\partial I|/2=2|I|$
  and both bases have valuation one. A set of a fixed size
  contributes $a^{e(I)} b_*^{2|I|-e(I)}$.
* Modulo $7^{2h}$ put $q=(b_*/a^2)^2,\ \theta=a/b_*-1$
  with $v_7(\theta)=2$. Treat the ones as $S$. Direct
  expansion gives
  $$
    P(G)=a^{2d}\sum_{F\subseteq E}
         \theta^{|F|}q^{|V(F)|}(1+q)^{d-|V(F)|}.               \tag{7}
  $$
  Indeed a word has normalized weight $q^{|S|}(1+\theta)^{e(S)}$.
  Every marked edge requires both endpoints one. Sum the
  unconstrained spins once after their union is taken.
  Keep $|F|<h$. The same identity gives the binary expansion
  after removing $2^d$ as in Square feedback.
* Modulo $41^{2h}$ keep the cuts of size at most $2h-2$
  since $v_{41}(b_*)=2$. For connectivity, the only
  zero-cut terms are $1$ and $a^{2d}$.

The first two reductions each cost $2^{O(h)}\operatorname{poly}(d)$
time and polynomial space. For the first form the generating
polynomial in the number of selected vertices before evaluation.
For the second divide out $(1+q)^d$ and use the number of
selected edges as degree. This division is safe at seven since
$1+q\equiv5\bmod7$. In the respective ground graphs $G$
and its line graph, the weights multiply on disjoint sets
with no intervening edge. For a subset $U$ let $F_U$ be
the restricted polynomial with constant one. The subset
difference of $\log F_U$ vanishes on disconnected supports
by additivity and starts at degree $|U|$ by inclusion-exclusion.
Sum the differences on connected supports of size below $h$
and exponentiate to degree $h-1$. List these supports by
depth-first walks of length at most $2h$ in degree at most
six, rejecting noncanonical walks, and compute each difference
by two subset enumerations. Exact rational arithmetic has
polynomial bit length by clearing the fixed denominators and
the factorials in both series. This proves the bounds, including
the effects of overlapping marked edges.

All three together have the alternative exponent
$$
 O\left(\log(2+d)+
  \frac{d^{7/8}+h\log^2(2+d/h)}{\sqrt{\log(2+d)}}\right).       \tag{8}
$$
For the first use a local indicator bit per vertex and enforce
the size by bin subtotals. Each selected vertex requests its
four neighbour bits to count $e(I)$, charging each edge only
at its designated endpoint. For the second, mark the chosen
edges themselves and take the OR of incidences locally. In
both cases only $O(h)$ positions are communicated by ranked
subsets between bins. For the third apply the equality comparison
filter of [Multiscale filter, Lemmas 1–2](../../joint-contraction/paper/multiscale-filter.md)
at cutoff $2h-2$. Use a baseline $B_{x_i x_i}$ on every
directed edge and expand in differences from $B_{x_i x_j}$.
Differences occur only on crossing edges. On accepted words
the truncation at $2h-2$ marked differences is exact. On all
others the filter is zero. Use connected tree bins of size
$O(d^{3/4})$ with $O(d^{1/4})$ tree cuts, and the ordered
bin-pair subset codes with the opposite bit on a request.
The nested tests cost $O(\sqrt d\log d+h\log^2(2+d/h))$
bits as in that note's Theorem 3. The digit and count choices
and local oracle fit the $d^{7/8}$ padding, giving (8) by
the same Boolean contraction. Restore all three residues by
ordinary integer Chinese remaindering.

Thus $h=O(d/((\log d)^{1/10}(\log\log d)^2))$ reaches the
$3/5$ exponent for this product of moduli. There is still
a linear bit-length gap to the full positive integer in (1).
In particular (4) does not truncate by small size. Every simple
degree-four graph has an independent set of size at least $d/5$
by greedy deletion. Every subset of that set survives individually
at the first digit, and the weight 897 is a unit there.

## 6. A sharp extra binary cancellation on connected graphs

**Theorem 5.** Let $A$ be the adjacency matrix and put
$\nu=\dim_{\mathbb F_2}\ker(I+A)$. Then
$$
               v_2(P(G))\ \ge\ d+\lceil\nu/4\rceil.            \tag{9}
$$
Equality holds on connected simple four-regular graphs with
arbitrarily large $\nu$, even with $\nu/d\to1/3$.
This bound also gives a polynomial-time zero test whenever
the requested precision does not exceed its right hand side.

**Proof.** Divide (7) by $2^d a^{2d}$. With
$\eta=\theta/4,\ m=(1+q)/2$, a set $F$ now contributes
$$
    2^{2|F|-|V(F)|}\eta^{|F|}q^{|V(F)|}m^{d-|V(F)|}.
$$
All three weights are odd with odd denominators. Fix the union
$D$ of the components with at least two edges. Write
$b=|V(D)|$, $c=2|D|-b$. A component with $e\ge2$
edges touches at most $e+1\le3(e-1)$ vertices, hence $b\le3c$.
After extracting its factors, the remaining sum is the matching
sum on $R=V\setminus V(D)$, with edge weight $w'=\eta q^2$
and uncovered vertex weight $m$.

Order $R$ and append one isolated vertex with uncovered
weight one if needed to give even order. Write $m_i$ for
the uncovered weights. Take the skew matrix with upper entries
$$
             C_{ij}=m_i m_j+(-1)^{j-i-1} w' A_{ij},\quad i<j
$$
where $i,j$ are positions in this order. In its Pfaffian,
expand the two terms of every pair. Call pairs using the second
term ordinary edges. For any fixed ordinary matching the
uncovered vertices pair with signed total equal to the product
of their weights. Indeed the skew matrix with all upper entries
one has Pfaffian one by expansion at its first vertex. For an
ordinary edge the parity of its crossings with these extra
pairs is the parity of the number of uncovered vertices strictly
inside it. Summed over the ordinary edges this equals the parity
of the sum of $j-i-1$, since each nested edge contributes
two endpoints and each crossing contributes one in both
directions. The built-in signs cancel it. Only the sign of
the crossings among ordinary edges remains.

As in [Sign jets](../../joint-contraction/paper/sign-jets.md), multiply by $1-2$ for each
such crossing to recover the unsigned sum, then expand in marked
crossings. With $t$ marks, the forced ordinary edges occupy
a set $T$ of at most $4t$ vertices. Group by the marked
pairs of edges and force all their edges in the Pfaffian.
The remaining signed sum is, up to an overall shuffle sign
and the forced edge factors, exactly the principal Pfaffian
on the complement of $T$, using the **original** positions
in $C$. In particular we pay $2^t$ before evaluating it.

Every vector in $\ker(I+A)$ has even sum, since all degrees
are even. Requiring zeros on $V(D)\cup T$ leaves at least
$\nu-b-|T|$ dimensions. Restrict them to the remaining
vertices, appending zero on the extra vertex if present.
These vectors are still independent and are killed by the
remaining matrix modulo two, which is $I+A_{\rm rem}+J$
with $J$ all ones. The determinant is divisible by two to
at least this nullity, by invertible row elimination modulo
two lifted to the odd-denominator ring. Since the determinant
is the square of the Pfaffian, each contribution has valuation
at least
$$
       c+t+\tfrac12\max(0,\nu-b-4t)\ \ge\ \nu/4.
$$
The last inequality uses $b\le3c$. Summing proves (9).

**Sharpness.** In each of $k$ copies of the circulant on
twelve vertices with directed steps 2 and 3, redirect the arc
$0\to2$ to vertex 2 of the next copy, cyclically. The result
is simple, balanced and connected. In an intact copy the
closed-neighbourhood kernel has dimension six. Its first
six bits determine the rest by the equations centred at
$3,\ldots,8$. The six hexadecimal masks
$dc1,642,c84,4c8,990,ee0$ satisfy all twelve equations and
have distinct coordinate basis vectors on the low six bits
(bit zero is least significant). In a rewired copy the equations
may fail only at 0 and 2. The syndrome is orthogonal to the
intact kernel by symmetry. Its projection to these two positions
is therefore zero since kernel words can prescribe both bits.
The rewiring now simply forces equality of all copy values
at 0 and separately of all at 2. Thus $\nu=4k+2$.

For the graph $E_0$ of a copy minus its deleted arc form
the two-by-two transfer matrix
$$
 W_{ij}=\sum_{x:x_2=i} B_{x_0 j}\prod_{uv\in E_0} B_{x_u x_v}.
$$
The two integer checks, each using at most $2^{12}$ words
per column, are
$$
 \operatorname{tr}W\equiv 2^{16}\pmod {2^{17}},\qquad
 \det W\equiv 2^{26}\pmod {2^{27}} .
$$
The answer is $\operatorname{tr}(W^k)$. Divide this trace
by $2^{13k}$ and call the result $z_k$. The recurrence
$z_{k+2}=u' z_{k+1}-v' z_k$ has $z_0=2$,
$z_1=u'=\operatorname{tr}W/2^{13}$ of valuation three and
$v'=\det W/2^{26}$ odd. Modulo four every odd term vanishes
and every even term equals two. Thus for every even $k>0$
the valuation is exactly $13k+1=12k+\lceil(4k+2)/4\rceil$.
For odd $k$ it is $13k+3$, by induction modulo sixteen
using the same recurrence. This finishes the proof. $\square$

### Predicting the next bit from the kernel

**Theorem 6.** Suppose $\nu=4s$. Fix any vertex order. For
$x\in\ker(I+A)$ count the unordered pairs of edges of the
induced graph on its ones with interleaved endpoints, calling
this integer $r(x)$. Then
$$
     2^{-d-s}P(G)\equiv
      \sum_{x\in\ker(I+A)}\binom{r(x)}s\pmod 2.                 \tag{10}
$$
The right side takes $2^\nu\operatorname{poly}(d)$ time
and polynomial space by direct enumeration. No full counts
on complementary graphs are required.

**Proof.** At valuation $s$ in the proof of (9), $c+t\le s$
and $\nu\le b+4t+2(s-c-t)\le c+2t+2s$.
Thus $c=0,t=s$, and the marks use $4s$ distinct vertices.
Each such selection contributes modulo two precisely when the
complementary Pfaffian is odd. Before deleting vertices the
binary matrix $C$ has exactly the original kernel, with
the dummy bit zero if present. Indeed in even order the
all-ones row times $C$ is the all-ones row, so a kernel
word has even sum and the all-ones matrix drops out.

Deleting a set of $\nu$ positions gives an invertible
principal submatrix precisely when restriction of the kernel
to these positions is bijective. If not injective, a nonzero
kernel word survives. If bijective, the coordinate space
of the remaining positions complements the kernel. A vector in
that space orthogonal to the entire space of remaining positions
is orthogonal also to the kernel, hence belongs to the kernel
and is zero. This proves the criterion.

Finally sum over all choices of $s$ distinct crossings,
allowing overlaps. A selection with endpoint union $T$
is counted once per kernel word equal to one on $T$.
The number of these words is even or zero unless restriction
has rank $\nu$, since the solutions form an affine space
when nonempty. Full rank forces $|T|=\nu$ and gives exactly
one solution. This is precisely the Pfaffian criterion above.
Counting in the other order proves (10), including $s=0$.
Although the crossing counts depend on the order, their
combined parity does not. $\square$

For example insert one five-vertex circulant with steps 1,2
and deleted arc $0\to1$ into the cycle of copies in Theorem 5.
Each removed arc now points to the deleted head of the next
copy. The five-vertex closed-neighbourhood matrix is all ones,
with nullity four and free prescription at its two terminals.
The same syndrome proof gives $\nu=4k+4$ at $d=12k+5$.
In fact (9) is tight **for every** $k\ge0$ here. With $C_5$
the corresponding transfer matrix, divide
$\operatorname{tr}(C_5 W^k)$ by $2^{6+13k}$.
At $k=0,1$ the two undivided traces are $64\bmod128$
and $2^{19}\bmod 2^{20}$ respectively by the finite sums.
The same recurrence as for $z_k$ preserves oddness. This
also gives arbitrarily large connected examples at the
exact multiple-of-four threshold in (10).

Changing the deleted arc in the twelve-vertex copies to
$0\to3$ leaves $\nu$ unchanged. At $k=1$ the two
17-vertex graphs have valuations 19 and 22. The right sides
of (10) give one and zero respectively. In the original
vertex order the numbers of candidate crossings are 71 and 70,
and in a permuted order they are 192 and 175.

## 7. Reproduction and scope

Run `python -B experiments/positive_four.py` from the research
directory. The [integer record](../results/positive_four.json)
includes the source hashes and the following finite audits.

* The first ten levels after the initial triangle give up to
  1,024 distinct rational ratios. The homogeneous evaluation
  matrices in degrees 1,3,5 have ranks 4,20,56 modulo
  1,000,000,007. The proof of Lemma 3 applies to all degrees.
* Both projective codebooks and all first-digit words are
  regenerated. Extra recursion tests include a deliberately
  forced infinity and random targets through 32 base-2269 digits.
  On the cubic incidence graph with three vertices per side,
  all 512 sign patterns are tested at one digit and 27 patterns
  at each of 2,3,4,7,16 digits. These checks sum the six outer
  bits with the actual recursively computed interior tables.
  One example is also materialized with 4,857 vertices and
  9,714 arcs to verify simplicity, connectivity and degrees.
* For circulants of orders 5 through 10 the integer sum is
  compared with the square construction, the independent-set
  residue and all three truncations for $h=1,2,3$.
* The record gives the exact transfer matrix, its trace and
  determinant, and 64 tests of the kernel dimension and valuation.
  The mixed examples compare (10) under three orders with
  separate trace computations up to 41 vertices. At order 17
  both graphs also use all 131,072 words. To compute the parity
  of the binomial weight, test that the one bits of $s$
  occur in $r(x)$, by expanding $(1+X)^{r(x)}$ over the
  binary field. The script uses bit planes over all kernel words
  for these small tests.

The new results are mathematical proofs with finite checks,
outside the Lean width theorem. Equation (8) uses the same
Boolean contraction bound as the earlier research notes.
Equations (9) and (10) concern the start of the binary expansion.
The target time for the entire integer on general graphs in
(1) remains open.
