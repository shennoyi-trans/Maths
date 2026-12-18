# An exact zero-field sum for split pairs of SAT variables

This continues [the independent elimination experiment](multiscale-filter.md).
We keep its minority matching and fixed-point-free involution \(P\).
The return permutation \(Q\) will split pairs. We count truth assignments
of the clauses
\[
       \neg x_i\lor x_{P^{-1}i}\lor x_{Q^{-1}i}
\]
with weight \(z\) for each start, a true bit preceded by a false
bit on its \(P\)-cycle. Denote the sum by \(Z(z)\).

## 1. Construction with a general cubic interaction graph

Use \(m\) chains. Chain \(i\) consists of \(l_i\ge2\) pairs of
variables. Within each pair \(P\) swaps the two variables. Each pair
except the last sends its two variables by \(Q\) to the next pair,
with prescribed swaps of total parity \(e_i\). The two outputs of
each last pair are sent by an arbitrary bijection to the inputs of
the first pairs. Every variable has three occurrences and every
clause has three distinct variables, even for self-returns.
Write \(n=2\sum l_i\). The last-to-first wires form a degree-two
bipartite multigraph on output pairs and input pairs. Orient its
alternating cycles. Chain indices on successive input pairs define
a permutation \(\sigma\). The output pair between inputs \(i\)
and \(\sigma i\) defines a permutation \(\pi(i)\) of the chain
indices. Use the orders of the two wires at each end induced by
traversal, first the entering and then the exiting wire, absorbing
the two necessary reorderings in \(e_i\).

Define a cubic bipartite multigraph \(G\) on vertices \(L_i,R_i\).
Its ordinary edges go from \(L_i\) to \(R_i,R_{\sigma i}\) and
its distinguished matching goes from \(L_i\) to \(R_{\pi i}\).
Every cubic bipartite graph with a specified perfect matching has
such a description by orienting the complementary cycles and
labelling the vertices. The SAT instance is connected if \(G\)
is connected, since each chain connects its ports. The construction
allows a linear number of chains of length two, so a linear number
of genuine splits. It also describes any given paired instance
with a partition into directed chains of length at least two of
this form. Consecutive pair-preserving links can be cut to make
shorter chains of length two or three when desired.

## 2. From four states to one binary spin

**Theorem 1.** Set
\[
    A=(z+2)^2,\quad B=2\sqrt{(z+2)(2z^2+3z+2)},\quad
    k_i=(z+2)^{l_i-2},\quad d_i=(-1)^{e_i} z^{l_i}.
\]
With spins \(x_i\in\{1,-1\}\) on \(R_i\),
\[
 Z(z)=\sum_x\prod_i H_i(x_i,x_{\pi i},x_{\sigma i}),
 \qquad
 2H_i(a,b,c)=
 \begin{cases}
 k_{\pi i} A-d_{\pi i}ab & a=c,\\
 k_{\pi i} B & a\ne c .
 \end{cases}                                                  \tag{1}
\]
The square root occurs an even number of times in each summand.
In particular \(Z(1)\) uses equal-spin weights
\((9\cdot3^{l_{\pi i}-2}\pm1)/2\) and a factor 21 for
each pair of changes, in addition to both \(k\)'s.

**Proof.** The two bits in one pair are unrestricted when equal.
If unequal, the true bit needs the corresponding incoming bit.
The transfer with rows indexed by outgoing bits is therefore
\[
 T=\begin{pmatrix}1&1&1&1\\0&z&0&z\\0&0&z&z\\1&1&1&1\end{pmatrix}.
\]
Regard two by two matrices as column vectors in row order. Put
\[
 U=\begin{pmatrix}2&z\\z&2\end{pmatrix},\quad
 V=\begin{pmatrix}2&2+z\\2+z&2+2z\end{pmatrix},\quad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]
Multiplication gives \(T^2=(UV^t+z^2 JJ^t)/2\) in vector
notation and \(TU=(z+2)U,\ TJ=zJ\). A swap acts by signs
\(+,-\) on these vectors and commutes with \(T\). Hence the
transfer of chain \(i\), including swaps, is
\[
 \frac{k_iUV^t+d_i JJ^t}2
 =\sum_{x=\pm1}\frac{V+xzJ}{2}
       \ \text{on the input}\ \otimes\
       \frac{k_i U+x(d_i/z)J}{2}
       \ \text{on the output}.                                \tag{2}
\]
Use the spin on the rank-one end \(V\) at the first pair of each chain.
The \(V\)-end matrix for a negative spin factors as
\((1,1+z)^t(1,1)\) and for a positive spin as
\((1,1)^t(1,1+z)\). Thus the two wires of an input pair
become separate vectors sharing one spin. Contract the row
from the preceding input pair and the column of the following
one against the \(U\)-end matrix between them. With \(j=\pi i\)
the four results, in order \(a,c=--,-+,+-,++\), are
\[
  (k_j A+d_j b)/2,\quad k_j(z+2),\quad
  k_j(2z^2+3z+2),\quad (k_j A-d_j b)/2 .
\]
Every cycle of \(\sigma\) has as many rises as falls. Replacing
the two unequal weights by their common geometric mean therefore
preserves each product. This gives (1) over the integers after
pairing the square roots, including all coefficients. \(\square\)

## 3. A polynomial algorithm with a parameter for the signs

**Theorem 2.** Given a vertex order for the matching construction
below, compute the rank \(r\) of its crossing form restricted to the
binary cycle space of \(G\). Then all of \(Z(z)\) can be computed
in polynomial space in \(2^r\,{\rm poly}(n)\) time. In particular
the time is polynomial when \(G\) is supplied with a plane embedding.
These statements include arbitrary twist parities and mixed lengths.

**Proof.** Expand
\[
 4H_i(a,b,c)=k_j(A+B)+k_j(A-B)ac-d_j(ab+bc),\quad j=\pi i.
 \tag{3}
\]
The four terms give weights \(w_i(S)\) for selecting none or
two of the three incident edges at \(L_i\), in order
\(\varnothing,ac,ab,bc\). At \(R_i\) summation over \(x_i\)
kills odd selections. Thus with \(C\) the cycle space,
\[
             2^m Z(z)=\sum_{x\in C}\prod_i w_i(x|_{L_i}).
 \tag{4}
\]
Keep repeated edges distinct even when two spins coincide.
Work at positive integral \(z=1,\ldots,n+1\), then interpolate
over the rationals. Quadratic arithmetic is exact, using the
positive root and ordinary rational arithmetic for square radicands.
The denominators \(k_j(A+B)\) used below are nonzero.

Replace every vertex by a triangle with one port per incident edge.
Use a unit external matching edge for an **unselected** edge.
An internal edge joining ports \(u,v\) has weight
\(w_i(uv)/w_i(\varnothing)\) at \(L_i\), and one at \(R_i\).
Multiply by \(\prod_i w_i(\varnothing)\) at the end. There
is a unique perfect matching per even selection and conversely,
since exactly zero or two ports per triangle need an internal
edge. Only the external edge indicators are needed to name
a matching.

For the sign calculation a subtlety matters. The individual
internal edge indicators are quadratic in the incident selections.
Use a vertex order with the three ports of each triangle consecutive.
No two internal edges cross in a matching. The internal edge
between the first and last port crosses exactly the one external
edge at the middle port when this internal edge is chosen. No other
internal edge contributes a crossing. Negate that one internal
edge in every triangle. It remains to correct the quadratic
\[
   q(x)=\sum_{\{e,f\}\ {\rm interleaved\ external\ endpoints}}
                          (1+x_e)(1+x_f)\pmod2.
 \tag{5}
\]
Here the external pairs in the sum are fixed by the port order.
The Pfaffian in this order, with the preceding internal signs,
is the desired sum with the extra sign \((-1)^{q(x)}\).
Flipping any external edge signs supplies arbitrary characters
of \(x\), with a known constant sign correction.

Restrict to cycle coordinates \(y\) in a fundamental cycle basis.
Let \(r\) be the binary rank of the polar form of (5) on these
coordinates. Eliminate one pair with polar pairing one at a time,
adding multiples of the pair to all remaining vectors to make
them orthogonal. In the resulting coordinates \(q\) is an affine
function plus \(\sum_{j=1}^{r/2}y_{2j-1}y_{2j}\), since removing
these products leaves zero polar form. For each product use
\[
     (-1)^{ab}=(1+(-1)^a+(-1)^b-(-1)^{a+b})/2 .
\]
This gives \(2^r\) Pfaffians, streaming one at a time. Extend
the characters to edge bits by binary elimination. Orthogonality
of the characters also shows every displayed Fourier coefficient
is nonzero. Pfaffian elimination by a nonzero entry pair and a
skew Schur complement takes polynomial time, returning zero
if no pivot remains in a positive dimension. Entries are ratios
of sub-Pfaffians by block elimination. Expanding any such minor
over matchings after clearing a common denominator shows that
the bit lengths are polynomial. The same holds for interpolation
and the sum, since the only varying entries change sign.

For the planar case embed each triangle in the rotation at its
vertex. Here is a direct reason why \(r=0\), independent of
any Pfaffian orientation theorem. Draw the vertex discs in the specified
order along a line, preserving the three port rotations by an
orientation-preserving deformation of the plane. Such moves
can be performed one disc at a time along simple paths avoiding
the other discs, shrinking first. Put all ports on the top
arcs in rotation order. Compare each resulting external arc
with the upper semicircle joining the same two ports.
Replacing one arc changes its crossing parity with the remaining
matching edges by a constant whenever that arc is present.
Indeed the old and new arcs form a closed curve modulo two.
Intersection parity with a path is the sum of the winding
parities at its two endpoints, by toggling on each transverse
crossing. All other ports occur exactly once as endpoints of
matching edges. Include the fixed internal edges in this argument,
drawn below the line. Thus the total parity changes by an affine
function of external selections. Initially there are no crossings,
and finally the crossing count is exactly (5), since the internal
edges are below the line and can be drawn without intersection
in each matching. This proves zero polar rank. For disjoint
components use separate embeddings. \(\square\)

## 4. A precision algorithm without any topological assumption

**Theorem 3.** For arbitrary split wiring in Section 1, one can
compute \(Z(1)\bmod 3^h\) in polynomial space and time of exponent
\[
 O\left(\log(2+n)+
 \frac{m^{7/8}+h\log(2+m/h)}{\sqrt{\log(2+m)}}\right),
 \qquad 1\le h\le n.
 \tag{6}
\]
More precisely all coefficients of \(Z(y-2)\) through degree
\(h-1\) are obtained over the integers within that bound.
At \(m=\Theta(n)\) this reaches the \(11/20\) time exponent
for \(h=O(n/((\log n)^{1/20}\log\log n))\) and the \(3/5\)
exponent with \(1/10\) in place of \(1/20\).

**Proof.** Use the asymmetric version of (1) before taking
geometric means. Put \(y=z+2\), and work with \(2H_i\).
On equal adjacent spins split its weight into
\[
               -d_j x_i x_j\quad+\quad y^{l_j}.
\]
Use the first term as baseline. Mark the second term, and mark
every change, using its full weight \(2y^{l_j-1}\) on a rise
and \(2y^{l_j-2}(2z^2+3z+2)\) on a fall. There are equally
many rises and falls even around a two-cycle. Thus \(a\)
marked equalities and \(b\) changes cost at least \(2a+b/2\)
powers of \(y\). Keep at most \(2(h-1)\) marks. This threshold
also works for a chain whose internal parity is negative.

For the unmarked part the \(x_j\) on every matching link looks
nonlocal. Multiply the product instead by the always-one factor
\(\prod_i x_i x_{\pi i}\). Every unmarked site now enforces
equality on the cycle with weight \(-d_j\). Every marked site
has its original marked weight times \(x_i x_j\). Thus the
matching transmits just a subset of positions, with one local
unary at each selected destination. Untouched cycles are summed
independently, including when there are linearly many such cycles.

For details of the time bound use the subset encoding of
[loop interaction, Proposition 6](loop-interaction.md). Cut the
\(\sigma\)-cycles into \(O(m^{1/4})\) bins of \(O(m^{3/4})\)
sites, keeping small cycles whole. Guess the counts of marked
links between each ordered bin pair, with total capped as above.
A list of length \(a\) and count \(b\) uses
\(\lceil\log_2\binom ab\rceil\) bits. Concatenation bounds the
total by \(O(\sqrt m+h\log(2+m/h))\). The path cut bits and
the count guesses fit the same overhead as in that proposition.
Each local entry can sum all internal marks and bits within
\(2^{O(m^{3/4})}{\rm poly}(n)\) time and polynomial space.
For polynomial weights evaluate at \(n+1\) distinct integers
and interpolate the **marked truncation** of degree at most
\(\sum l_i\) before taking the low degrees. Values have
\(O(n\log(2+n))\) bits, so signed-digit selection per bin
can use small moduli. Evaluate the integer marked sum modulo
each integer from 2 through \(N=100(n+2)^3\) separately. Their
least common multiple is at least \(2^{N-1}/N\), since it is
divisible by every binomial coefficient in row \(N-1\) by
the factorial valuation formula (each prime power contributes
at most one). This suffices at points \(y=0,1,\ldots,n\)
by bounding each product by \((10(n+2))^{2n}\) and the term
count by \(4^m\). Reconstruct the signed integers by common
residues, then divide by \(2^m\) over the rationals. The
digit choices now cost \(O(m^{1/4}\log\log(4+n))\) in the
exponent, absorbed by (6) by separating \(m\le\log(2+n)\)
from larger \(m\). Apply the Boolean contraction as in that
proposition with scale the numerator of (6). The degree and
local exponential cost fit its nine-tenths power. The omitted
terms vanish in the low coefficients and the exact division
there follows from (1). Evaluate at \(y=3\) modulo \(3^h\).
\(\square\)

## 5. A large separation between the two drawings

For even \(m\ge4\), take \(\sigma i=i+1,\ \pi i=i-1\)
modulo \(m\), all lengths two and \(e_i=i\bmod2\). Number
variables \(4i,\ldots,4i+3\) in traversal order, using the
swap on the first link. The graph \(G\) is a prism. Its two
rims consist of the \(L_iR_{i\pm1}\) edges (even and odd left
indices on different rims), and the \(L_iR_i\) edges form the
rungs. Thus the full polynomial is computable in polynomial time.

In the actual SAT incidence graph write \(v_i\) for variable
\(i\) and \(c_i\) for its negative clause. The following paths
form a subdivision of \(K_{3,3}\) with shores
\(\{v_5,v_6,v_7\}\) and \(\{c_6,c_7,v_9\}\).
The three paths to \(c_6\) are single edges. For \(c_7\) use
the single edges from \(v_6,v_7\) and
\(v_5,c_4,v_4,c_7\). To reach \(v_9\) use
\[
\begin{split}
 &v_5,c_5,v_2,c_3,v_3,c_8,v_9,\\
 &v_6,c_9,v_9,\\
 &v_7,c_{12},v_{13},c_{13},v_{10},c_{11},v_9 .
\end{split}
\]
Indeed \(Q(4i+2)=4(i+1)+1,\ Q(4i+3)=4(i+2)\) modulo
\(4m\). Translation by \(16j\), for \(0\le j<\lfloor m/4\rfloor\),
gives vertex-disjoint copies. Planarizing the incidence graph
by deleting vertices therefore costs linearly many deletions.
This prism example itself has bounded width along the chain
order. The general planar algorithm also covers cubic bipartite
graphs of unbounded width.

## 6. Keeping the nonplanar part and eliminating the rest

**Theorem 4.** Suppose deleting \(t\) supplied edges from \(G\)
leaves a plane graph. Then all coefficients can be computed
in \(2^{2t}{\rm poly}(n)\) time and polynomial space.
More generally take any decomposition of \(G\) into vertex
parts whose induced graphs have plane embeddings, and let
\(b\) be the total number of edges between parts. The same
task takes time of exponent
\[
 O\left(\log(2+n)+b/\sqrt{\log(2+b)}\right)                   \tag{7}
\]
and polynomial space, provided each part has a bounded number
of boundary edges. The degree condition can be relaxed as below.

**Proof.** Use the plane rotations of the retained edges in
Theorem 2 and insert deleted ports in any gaps. On the subspace
with deleted coordinates zero the polar form vanishes. Indeed
all deleted matching edges are present there, so their crossings
give only an affine function. For the other edges use the plane
drawing argument with **both endpoints of each deleted matching
edge removed**, fixing their ports as already matched. Internal
triangle matches remain below the line. A polar matrix with
a zero block of codimension at most \(t\) has rank at most \(2t\).

For (7), condition on the selection bits of all boundary edges.
At a part, impose the specified external statuses, deleting
ports for boundary edges used by the matching, and retaining
ports for boundary edges used in (4). Use one consecutive block of
remaining ports per vertex. Compute the affine space of internal
edge selections with even total parity at each vertex including
the boundary. If empty, return zero. Each feasible selection
gives a unique internal matching. Negate an internal edge exactly
when it skips one remaining port. On this affine space the
external crossing polynomial is affine by the plane argument
on the remaining ports. Determine its constant and linear part
by evaluating a particular solution and its translates along
a basis, and use one corrected Pfaffian. Retain the original
normalization per left vertex. The empty matching has weight one.

There are \(b\) shared bits between the resulting polynomial-time
oracles. The entries lie in the same quadratic field. Multiply
back the normalizations in each part, so coordinates in the
basis \(1,\sqrt{(z+2)(2z^2+3z+2)}\) are integers of polynomial
bit length, using just the rational coordinate for a square.
Discard closed components by direct multiplication. To avoid
paying one digit choice per part, distribute bounded-degree
parts into \(O(b^{1/4})\) bins with \(O(b^{3/4})\) boundary
incidences per bin. Evaluate by enumerating internal bits and
multiplying the exact part values. Use the small-modulus digit
procedure of Theorem 3 with a coordinate and sign per bin,
now with scale \(O(b)\). Increasing the polynomial upper limit
on the moduli if necessary covers the quadratic products.
Apply [the Boolean contraction](joint-contraction.md) after
subdivision of shared bits and restore the normalization in
(4). This proves (7), also when each part has up to \(O(b^{3/4})\)
boundary incidences by greedy packing. For bounded \(b\) use
direct evaluation. \(\square\)

For example \(b=O(n/(\log n)^{1/10})\) gives time exponent
\(O(n/(\log n)^{3/5})\), even with arbitrary inter-part matching.
The gain is conditional on the stated partition of the transformed
graph. For a graph requiring a linear boundary this estimate
recovers the square-root denominator.

## 7. The missing state when every pair splits immediately

For length one a local two-term decomposition across the two
inputs versus the two outputs is impossible at \(z=1\). The
upper left three by three minor of \(T\) is \(z^2\) and its
first and last rows coincide. In particular the rank is three
over every field at one. There is a precise extra term. For
\(u=(1,-1,-1,1)^t,\ v=(1,0,0,-1)^t\),
\[
  T= \frac{UV^t}{2(z+2)}+\frac z2 JJ^t
                         +\frac{z}{z+2}uv^t .                 \tag{8}
\]
This follows by entrywise multiplication. The last term \(N\)
obeys \(TN=NT=0\) and \(N^2=0\). One ordinary consecutive
link of pairs annihilates it even when the two wires are swapped.
Under a split there is no such identity. Replace every \(T\)
by the first two terms. At \(z=1\) the resulting sum still obeys
(1) with \(l_i=1\) over the rationals. For six variables, set
\(\sigma i=i+1,\ \pi i=i-1\) on three pairs and take no swap
in traversal coordinates. This gives the physical permutation
\(Q=(3,4,5,0,1,2)\) in zero-based notation. Direct counting
gives \(8+12z+9z^2\). At one the uncorrected answer is
\(810/27=30\), the three single corrections are \(-9/27\)
each, and all higher corrections vanish. The total is 29.

More generally (8) provides a systematic way to retain every
correction on **arbitrary** \(Q\) when \(P\) consists of pairs.
Take every pair as a singleton chain and order its two ports by
the alternating traversal, recording swap parity as before.
At a site selecting \(N\) put the vector \((1,-1)\) on each
outgoing wire. Its input matrix \(\operatorname{diag}(1,-1)\)
is the sum of \((1,0)^t(1,0)\) and \(-(0,1)^t(0,1)\).
Thus this site has two marked choices, each with scalar
\(\pm z/(z+2)\). Swapping its two inputs or outputs preserves
the term. All other sites use (2) with \(l_i=1\).
After fixing these choices the remaining weights can still be
summed by (4) except at the marked factors and their neighbours.

For clarity, take \(z=1\) and let \(a\) be the number of selected
sites. For each factor involving a marked input or output keep the
actual asymmetric contraction. There are at most \(3a\) such
factors. To make all remaining factors symmetric, insert on **every**
step of each \(\sigma\)-cycle a ratio of potentials depending
on its two endpoint spins, using a dummy plus spin at marked
sites. Use the ratio \(\sqrt{7/3}\) on a rise, its inverse on
a fall and one otherwise. The full product of ratios is one.
This symmetrizes the unaffected rows without assuming that the
unaffected runs close. All corrected rows now lie in
\(\mathbb Q(\sqrt{21})\). Expand each affected row in the eight
Walsh characters of its incident spins (constant on missing
arguments). Sum dummy spins with a compensating factor \(1/2\)
per dummy. For fixed local characters the unmarked rows must
be even as in (4), while at the right vertices the fixed marks
prescribe the parity of the remaining edges.

When \(G\) is plane, this last sum requires one Pfaffian.
Delete the affected left vertices and fix the corresponding
right ports as internally required for selected character bits
or absent for unselected bits. The partial-triangle proof of
Theorem 4 applies. For crossing rank \(r\) use the restriction
of (5) to the affine space of completions. Differences belong
to the full cycle space, so the rank does not increase. Edges
removed from the drawing contribute at most affine corrections.
Thus for \(t\) possible singleton chains among the longer ones,
the full answer at one takes
\(2^{O(t)+r}{\rm poly}(n)\) time in polynomial space. The two
endpoints of an ordinary chain may be ordered independently,
since its internal swaps have been incorporated in the sign of
\(J\). With \(t\) linear the correction count remains a barrier
for this procedure.

## 8. Summing the densest correction layer on arbitrary returns

Now use \(m\) pairs, all of length one. Allow all simple \(Q\).
Put \(w=(1,-1)^t,\ f=(1,2)^t,\ g=(1,1)^t\). A marked
output emits \(w\) on both wires. An unmarked input accepts
either \(f\otimes g\) or \(g\otimes f\) at one. A marked
input uses \(D=\operatorname{diag}(1,-1)\). Since
\(w^tg=w^tDw=0\), two marked outputs can never meet the
same input. A single hit at an unmarked input forces \(f\)
on the hit leg and leaves \(-g\) on the other. A single hit
at a marked input leaves \(Dw=g\). Hence every hit cuts off
the dependence of the remaining wire on the spins.

**Theorem 5.** Introduce a formal multiplier \(t\) for the term
\(N\) in (8), setting \(z=1\). The resulting rational scalar
\(F(t)\) has degree at most \(\lfloor m/2\rfloor\). For even
\(m\), the coefficient at \(m/2\) is zero if any cycle of
\(\sigma\) is odd. Otherwise, with \(c\) cycles, it is
\[
                      2^c(-1/3)^{m/2}.                        \tag{9}
\]
For \(0\le h\le m\) all layers \(m-2a\le h\) with \(a\)
marks together are computable in polynomial space and time
\[
             {\rm poly}(m)\,2^{O(h)}
                   \sum_{j=0}^h\binom mj .
 \tag{10}
\]

**Proof.** Let \(u_i\) indicate whether output \(\pi i\) is
marked. The input at \(i\) is unhit precisely when both \(u_i\)
and \(u_{\sigma^{-1}i}\) vanish. Therefore the unhit set \(D_0\)
has size \(m-2a\) in every surviving pattern. At saturation
the \(u\)'s alternate, giving the cycle test. Every unmarked
output is tested by \(g\) on both sides, so its scalar at its
forced spin is \(g^t(U/3\pm J)g/2=1\). There is one factor
\(-1\) for each unmarked input and \(1/3\) for each marked
output, giving (9).

For other layers choose \(D_0\) only. On every cycle meeting
it, fix zeros on both adjacent outputs for each member, and
propagate alternating relations elsewhere. Reject inconsistency.
Untouched cycles must alternate, each with one free bit.
There are at most \(2|D_0|\) output positions adjacent to
unhit inputs. Let \(A_0\) be their **chain indices**. They
are unmarked. To evaluate them we need only the forced spin
of an input in \(A_0\setminus D_0\), determined by the two
adjacent \(u\)'s there. Guess only the alternating phases of
untouched cycles meeting \(A_0\). The statuses of the unhit
inputs themselves are determined by whether their chain
outputs are marked, so also guess the phases of cycles meeting
\(\pi^{-1}D_0\). This costs at most \(3|D_0|\) bits.
For each unhit input expand either its two spin choices or
the two entries of its diagonal \(D\). If its own output is
unmarked and outside \(A_0\), that output gives one separately
for each spin. Use the actual two incident vectors to evaluate
the outputs in \(A_0\). All other unmarked outputs have two
\(g\)'s. Take the global factor \(3^{-a}\) and one minus
sign per hit unmarked input, numbering \(m-a\) minus the
number of unhit unmarked inputs. Unexposed cycles now contribute
two independently. This enumerates each nonzero expansion
exactly once and proves (10). \(\square\)

**Theorem 6 (batching the exceptions).** In the setting of
Theorem 5, restore the start variable \(z\). Compute **all**
polynomials
\[
      (z+2)^m[t^a] F(t,z),\qquad 0\le m-2a\le h,
\]
in polynomial space with time exponent
\[
 O\left(\log(2+m)+
 \frac{m^{7/8}+h\log(2+m/h)}{\sqrt{\log(2+m)}}\right).           \tag{11}
\]
Use zero for the entropy term at zero. This includes the band
\(h=O(m/((\log m)^{1/10}\log\log m))\) at the \(3/5\) time
exponent, on **all** simple returns without a graph hypothesis.
At saturation the unscaled coefficient is exactly
\(2^c(-z^2/(z+2))^{m/2}\) when all cycles are even.

**Proof.** At general \(z\) use \(f=(1,1+z)^t\) and
\(w^tf=-z\). The unmarked output matrix is
\(M_b=(U/(z+2)+b(-1)^{e_j}J)/2\), where \(b=\pm1\).
Crucially \(g^tM_bg=1\) for either spin. A single hit gives
\(-zg\) on the unmarked input in its forced spin and \(g\)
on a marked input, the latter also paying \(z/(z+2)\) for
the marked site. Hence the proof of (9) applies. Clear the
denominators of the original marked transfer at each pair by
\(z+2\), giving polynomials of degree at most two per pair.
Evaluate at \(1,\ldots,2m+1\) before interpolation.

Here is an explicit protocol at one such evaluation. Keep the
local variables \(u_i\) in \(\sigma\)-cycle order, using bins
as in Theorem 3. Verify that adjacent ones are forbidden. Each
input \(i\) can see \(u_{\sigma^{-1}i},u_i\), so knows whether
it is unhit. An unhit input chooses one of two labels. The label
means a spin if unmarked, or the index of a nonzero diagonal
entry of \(D\) if marked. A hit input has a definite forced spin
if unmarked. Its remaining vector is \(g\) after the scalar is
extracted, also when marked. In the bin use the following lists.

* Each unhit input \(i\) requests \(u_{\pi^{-1}i}\), the single
  bit specifying whether its chain was marked. It can now supply
  both its actual vectors to its two neighbours on the cycle.
  Charge the diagonal sign at the input when appropriate.
* At output position \(i\) with either adjacent input unhit,
  request the spin of input \(j=\pi i\). This output is always
  unmarked, so its input is unmarked as well. The reply is
  determined by the two neighbouring bits at \(j\) if hit,
  and by the chosen label if unhit. Apply the full matrix \(M_b\)
  to the two supplied vectors. Every other unmarked output
  contributes one. Marked outputs already contributed their
  \(w\)'s in the hit rules.

These are two lists of at most \(h,2h\) requests respectively,
each on a known permutation. The receiver in the second list
can reply from local information, even before deciding which
interpretation a label has. Recipients verify the actual reply
bits and owners verify the exact requested positions. For a
cycle edge cut by a bin boundary also communicate the relevant
local bits, statuses and labels in constant space. All weights
are charged once. In particular, with \(d\) unhit unmarked
inputs the scalar outside the bin products is
\[
      (z+2)^m\left(\frac z{z+2}\right)^a(-z)^{m-a-d}.
\]
Obtain \(d\) and \(a\) by bin subtotals, and clear \(2(z+2)\)
at every output by a common scaling inside the bins. Every
assignment and expansion choice then has one consistent
description. Nothing is guessed about phases on unused cycles.

The two subset lists and replies take
\(O(\sqrt m+h\log(2+m/h))\) shared bits in total at fixed
bin-pair counts, by the same concatenation as in Theorem 3.
Each site can issue and receive only constantly many requests,
so the incident bit count and local time exponent are
\(O(m^{3/4})\). The integer bit lengths are polynomial in \(m\).
Apply the signed digit procedure and Boolean contraction of
Theorem 3, restoring the global factors and divisions exactly
afterwards. This proves (11). \(\square\)

The forced-spin step uses both \(Q\) wires after their split.
At intermediate mark counts, linearly many outputs can still
need the distant spin. The sparse-list argument gives no exponent
improvement in that range.

## 9. Finite checks and limitations

Run `python -B experiments/split_pairs.py` with NetworkX installed.
The [record](../results/split_pairs.json) contains 319 chain tests,
with 315 independent truth enumerations. We test the spin polynomial
at a full interpolation set in each of those 315 cases. For the
Pfaffian calculation we check 1,276 finite-field values including
crossing ranks 0, 2, 4 and 6. Symplectic elimination is checked
against a full Walsh transform for cycle dimensions at most 12.
77 additional values are reconstructed as exact integers using
moduli with product larger than the entire nonnegative answer bound.
All five prisms have nonplanar physical incidence graphs. Their
counts at 16, 24, 32, 40 and 48 variables are 6,848, 561,454,
46,320,836, 3,821,290,282 and 315,247,851,200 respectively.

104 further tests include singleton chains, with some repeated
controls. In 101 tests of all-singleton instances the algorithm
of (10) is checked at one against the individual correction subsets.
There are 927 positive-integer interpolation checks of their sum
against the original truth polynomial and 828 comparisons of the
individual layers against multiplying the original four-state
matrices with the correction parameter on the physical wires.
An initial test implementation multiplied the antisymmetric
coefficient by an extra \(z\), which passed at one. The separate
physical calculation and the general interpolation tests use
the corrected coefficient \((z+2)\) after clearing denominators.
These calculations test finite identities. They do not implement
the asymptotic Boolean solver or its bin packing. No Lean replay
of these new statements is claimed.
