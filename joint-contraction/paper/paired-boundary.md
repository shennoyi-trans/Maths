# An exact middle coefficient on cubic SAT networks with paired ports

This note addresses the scalar problem in [exterior completion](exterior-completion.md).
The input includes a block description. We work at the original counting
point with integer coefficients. This is a research derivation with
[reproducible checks](../experiments/paired_boundary.py), separate from
the Lean width results.

## 1. A family and the complete answer

Take any connected bipartite cubic base multigraph with \(b\) vertices
on each shore. Number the three incidences locally. A base edge carries
two physical wires and has a twist bit \(\tau_e\) indicating whether
to interchange them. Give it a nonnegative integer length \(l_e\).
Write \(B=\sum_e l_e\). Let \(C\) be the four binary triples of even
weight. All clauses below are positive unless stated otherwise.

* At a left vertex introduce six variables \(x_{i,a}\) for \(i=1,2,3\)
  and \(a=0,1\). For each \(w\in C\) take the clause on
  \(x_{1,w_1},x_{2,w_2},x_{3,w_3}\). The three pairs of variables
  are the outputs.
* At a right vertex use four variables \(y_w,\ w\in C\).
  At input \(i,a\) take the clause on that external bit and the two
  \(y_w\) with \(w_i=a\). Mark a **demand** if both internal
  literals fail. This is exactly the two-local-literal test of
  exterior completion on these six clauses. Let \(z\) mark the
  number of demands at the right vertices only.
* From the left to the right, insert \(l_e\) copies of the following
  two-input, two-output block in series, twisting the final pair.
  Index its six variables \(u_0,\ldots,u_5\) by the edges of \(K_4\)
  in order \(01,02,03,12,13,23\). Take one clause on the three
  edges at each vertex, negating the occurrence at the larger end
  of each edge numbered \(0,2,3,5\). Add the two clauses
  \[
       (a\vee u_1\vee\neg u_2),\qquad
       (b'\vee\neg u_3\vee u_4)
  \]
  on the incoming pair \(a,b'\). Send \(u_0,u_5\) to the next
  block or right vertex. This uses the block convention of
  [boundary cycles](boundary-cycles.md) with new parameters.

Every occurrence of a transmitted bit refers to its single original
variable. Each variable occurs exactly three times, all clauses
contain three distinct variables, and the graph is connected.
There are \(N=10b+6B\) variables and equally many clauses.
For \(B=0\) no two clauses share two variables. Within the end
blocks this follows from the even triples. In a serial block
the two edge pairs \(1,2\) and \(3,4\) each meet at a vertex
of \(K_4\), so the decorated incidence graph has four-cycles.

Write \(Z_\tau(z)\) for the sum of \(z^{\#\text{demands}}\) over
all satisfying assignments. Define
\[
 A(z)=139804089140+83882453484z+
                 13980408914z^3+586983424z^6 .
\]

**Theorem 1.** If every \(l_e\ge2\), then
\[
 Z_\tau(z)=29^{B-6b}A(z)^b+
      (-1)^{B+\sum_e\tau_e}(-2)^b z^{3b}.                      \tag{1}
\]
In particular at length two throughout the complete count is
\[
       238253934962^b+(-1)^{\sum_e\tau_e}(-2)^b .
\]
The whole polynomial is computable in polynomial time and space.
The single correction belongs to the exact middle of the \(6b\)
marked positions. It survives at full counting precision \(N+1\).
Changing one twist changes the count by \(2^{b+1}\) in absolute
value, first visible modulo \(2^{b+2}\).

For **arbitrary** nonnegative lengths, even zero, the second term
of (1) is unchanged, and the first term is replaced by the
twist-average polynomial. In particular the difference, degree
and precision assertions hold even on the positive simple cubic
formulas with \(B=0\).

## 2. Proof by summing the two ends together

Use pair states \(00,01,10,11\), swap matrix \(S\), and column
\(d=(0,-1,1,0)^{\mathsf T}\). The alternating projector is
\(P_-=(I-S)/2=dd^{\mathsf T}/2\), and \(P_+=(I+S)/2\).
Let \(L\) be the indicator table of the four left clauses, and
\(R\) count internal assignments at a right vertex indexed by
its three demand pairs. Each table is invariant under swapping
the two states of **any two** pairs, by translating the even words
by the corresponding even mask. This remains true with weight
\(z^{\#\text{demands}}\). Their alternating contractions are
\[
       L(d,d,d)=4,\qquad R(d,d,d)=-4z^3.                      \tag{2}
\]
In the first, only one-hot pairs contribute. The three zero
positions must form an odd triple to avoid violating a clause,
and the product of the three signs is positive. In the second,
exactly one \(y_w\) must be true for all three pairs to be
one-hot. Its complementary word gives the demand positions.

The transfer from incoming to outgoing pair at one serial block
is obtained by summing the four internal bits at fixed outputs:
\[
 T=\begin{pmatrix}
 6&5&5&6\\8&6&7&8\\8&7&6&8\\10&8&8&10
 \end{pmatrix}.
\]
This small integer table can be obtained by checking the 64
assignments against the four vertex clauses and accumulating
the two gate tests. From output bit \(x\) to demand \(u\)
the final test has matrix \(H_{x,u}=[u\le x]\), tensored on
the two wires. Both \(T\) and \(H^{\otimes2}\) commute with
the swap. On \(d\) their eigenvalues are \(-1\) and \(1\).

Expand each edge \(T^{l_e}S^{\tau_e}H^{\otimes2}\) by its two
projectors. A mixed choice of signs at a vertex vanishes by swapping
one plus and one minus pair in its table. Thus all edges in a
connected graph must choose the same sign. The all-minus value
is (2) raised on the two shores with \(2^{-3b}\) from the
projectors and the edge eigenvalues. This gives exactly the
second term. The all-plus contribution is the uniform average
over twists, with no dependence on their individual values.

For the latter use the following integer rank identity with
\(r=(22,29,29,36)^{\mathsf T}\),
\(s=(16,13,13,16)^{\mathsf T}\):
\[
     2T^l=29^{l-2}r s^{\mathsf T}+(-1)^l dd^{\mathsf T},
                                      \qquad l\ge2.             \tag{3}
\]
Check it at two by multiplication, then use
\(s^{\mathsf T}T=29s^{\mathsf T}\). Thus the all-plus sum
factors across vertices, despite each whole edge still having
rank two. The left contraction at \(r\) is \(1146452\).
On the right, \(s^{\mathsf T}H^{\otimes2}/2=(29,29/2,29/2,8)\).
Zero, one, two, or at least three true internal bits contribute
respectively \(512z^6,(24389/2)z^3,73167z,121945\).
With two true even words there is exactly one coordinate in
which they agree. Multiplying the right polynomial by the left
constant gives \(A\), proving (1). All divisions in the proof
are rational identities. The displayed final formula is integral
and can be reduced at any precision. \(\square\)

### A joint expansion with an arbitrarily long zero interval

Keep a formal interpolation variable \(t_e\) at each return and
replace \(S^{\tau_e}\) by \(P_++(-1)^{\tau_e}t_e P_-\).
The preceding cancellation proves that the only nonconstant
monomial in the contracted answer is \(\prod_e t_e\). In
particular every proper-subset coefficient, even with the full
demand polynomial attached, loses the twist parity. The same
holds for the average count conditional on any **proper**
subset of twist bits under the uniform law. The formula supplies
the missing statistic from the actual wiring in linear time.
This obstruction concerns specified averaged data, not an algorithm
which also inspects the wiring.

## 3. A tractability test with linearly many exceptional edges

Consider any family of blocks with the end symmetries of Section 2,
and arbitrary integer edge transfers commuting with the swap.
The alternating space is one-dimensional, so the entire minus
term is a product of local contractions in polynomial time.
Retain an edge only when its plus restriction has rank greater
than one. Zero transfers in the plus space kill that contribution.
Split a rank-one restriction into the incident vertices. Strip
leaves in the remaining graph, remove components that are cycles
and suppress degree-two paths. Denote the number of remaining
degree-three vertices by \(k\). Compute this parameter on the
original graph after deleting the separated edges, allowing
parallel edges and loops during suppression.

**Theorem 2.** For polynomial-bit integer data and fixed block
arity the exact answer is computable in polynomial space and time
\[
             \operatorname{poly}(N)\,2^{O(k/\sqrt{\log(2+k)})}.
                                                               \tag{4}
\]
This includes every coefficient of the marked polynomial when
the edge transfers are constant and marks are confined to vertices.
In particular for \(k=O(N/(\log N)^{1/20})\) it reaches the
\(11/20\) exponent. For the SAT family retain exactly the edges
of length zero or one. The ranks of the plus restrictions at
lengths zero, one and two are respectively three, two and one.
For example the symmetric matrix of \(T\) in pair coordinates
\(00,\{01,10\},11\) is
\(\left(\begin{smallmatrix}6&10&6\\8&13&8\\10&16&10\end{smallmatrix}\right)\).

**Proof.** Clear denominators of each projector locally by scaling
it by two. The final division by \(2^{3b}\) is exact on the
sum, performed over integers. Integer rank-one splitting is
available by taking a primitive row. The remaining bonds have
bounded dimension and paths can be contracted by matrix products.
Entries have polynomial bit length by the product bound over
the contracted pieces. Use two Boolean wires for a pair, including
zeros on any unused states. There are \(O(k)\) wires after
suppression. Apply the long-product precision reduction and
batching of [hidden sums, Corollary 4](hidden-sum.md), using
the [source contraction proof](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
at Boolean scale \(O(k)\). For \(k=0\) use direct tree and
cycle evaluation. Polynomially many integer evaluations and
ordinary rational interpolation suffice for marks of total
polynomial degree. This proves (4). \(\square\)

There is a deterministic illustration on every connected cubic
bipartite base. Retain a spanning tree plus one more edge. This
leaves \(2b\) of the \(3b\) edges entirely undecorated with \(k=0\).
Decorate only the other \(b\) edges twice. The resulting connected
formula has \(22b\) variables, and all its marked coefficients
take polynomial time, independently of the topology and twists.

### Near the percolation threshold

**Theorem 3.** Put \(R=\log_2 b\), \(d=\lceil R^{1/60}\rceil\).
Suppose at most \(O(b/d^3)\) base vertices have nontree radius-\(d\)
balls. Independently retain each edge with probability at most
\(1/2+C/d\) for a fixed \(C\), using lengths zero or one
there and two elsewhere. Except with probability
\(\exp(-b^{1-o(1)})\), **all** twists on that realization
admit the full-polynomial bound
\[
                 2^{O_C(N/(\log N)^{11/20})}
                     \operatorname{poly}(N)
\]
with polynomial space. The same conclusion holds for any fixed
positive power \(d=\lceil R^\alpha\rceil\), \(0<\alpha<1\),
with exponent power \(1/2+3\alpha\) and the corresponding
radius, exception and probability assumptions.

**Proof.** A surviving degree-three vertex in the leaf-stripped
graph has three retained nonbacktracking arms of length \(d\).
On a tree ball the three events use disjoint edges. For a
given first edge, at the homogeneous upper probability
\(p=1/2+C/d\) (take \(b\) sufficiently large), the probability
of an arm of length \(j\) obeys
\[
      x_1=p,\qquad x_{j+1}=p(2x_j-x_j^2).
\]
The reciprocal satisfies
\(x_{j+1}^{-1}\ge (2p)^{-1}(x_j^{-1}+1/2)\).
As \((2p)^d\le e^{2C}\), it follows that
\(x_d\le 2 e^{2C}/(d-1)\) for \(d\ge2\).
Thus the expected number of qualifying vertices, including all
bad balls unconditionally, is \(O_C(b/d^3)\).

Changing one edge changes this count by at most \(6\cdot2^d\).
The bounded-differences estimate at deviation \(b/d^3\) gives
failure probability at most
\(\exp[-b/(54d^6 4^d)]\). Indeed the successive conditional
expectation differences have conditional range length at most
the change bound. For a centered variable of range length \(a\)
the log moment generating function has second derivative at most
\(a^2/4\), by the variance under exponential tilting, so it is
at most \(t^2a^2/8\). Iterate and optimize. Each branch vertex
counted by \(k\) qualifies. Now \(N=\Theta(b)\) and (4)
gives the result by monotonicity of its exponent up to constants.
The whole argument is independent of twist bits. \(\square\)

The radius assumption is compatible with the expanding bases
of [exterior completion, Section 2](exterior-completion.md).
In a random union of three uniform matchings, revealing a
radius-\(d\) ball uses \(O(2^d)\) queries with collision chance
\(O(2^d/b)\) each. Thus the expected number of bad balls is
\(O(4^d)\), an \(o(b/d^3)\) quantity. This gives the required
condition with high probability, also after conditioning on
simplicity. The exponential tail above conditions on a suitable
base. No random choice of the formula's signs is assumed.

### Arbitrary topology, including many short cycles

**Theorem 4.** For every connected cubic bipartite base, let
each edge independently remain exceptional with probability at
most \(p=1/2+\epsilon\), \(0\le\epsilon\le1/4\). Use lengths
zero or one on exceptional edges and two on the others. For
any integer \(2\le s\le b\), and any \(t>0\), except with
probability at most
\[
                       \exp(-t^2/(6bs^2)),
\]
the full count and every marked layer for all twists admit a
polynomial-space algorithm with exponent
\[
 O\!\left(s+
          \frac{K}{\sqrt{\log(2+K)}}+\log b\right),\qquad
 K=b(\epsilon+s^{-1/2})+t.                                  \tag{5}
\]
In particular \(s=\lceil b^{1/4}\rceil,\ t=b^{7/8}\) gives
failure probability \(\exp(-\Omega(b^{1/4}))\) and exponent
\[
                 O((\epsilon b+b^{7/8})/\sqrt{\log b}).
\]
This meets the target for \(\epsilon=O((\log b)^{-1/20})\)
and is polynomially smaller at criticality. The exceptional set
is part of the input. The algorithm always computes the exact
value, with the probabilistic guarantee applying only to its cost.

**Proof.** Split the plus contribution into components. Sum any
component of fewer than \(s\) vertices by direct enumeration in
\(2^{O(s)}\) time. Large components together have at most \(V_s\)
branching vertices, where \(V_s\) counts vertices in components
of size at least \(s\). Apply (4) to their union.

Breadth-first exploration from one vertex is dominated by a
process with three potential first children and two potential
children at each subsequent vertex, each accepted independently
with probability \(p\). Indeed charge only previously untested
edges to fresh trials, padding with independent unused trials,
and discard collisions. This works on any multigraph in the
theorem. For a single already accepted child let \(X\) be its
total progeny including itself, possibly infinite. Then for
\(0<z<1\), \(f=\mathbb E z^X=z(1-p+pf)^2\).
Writing \(w=1-f\) gives
\[
           zp^2 w^2=(1-z)+(2zp-1)w.
\]
At \(z=1-1/s\) this implies
\(w^2\le 8/s+16\epsilon w\), hence
\(w\le16\epsilon+\sqrt{8/s}\). For the root process \(Y\)
the generating function is \(z(1-pw)^3\). Since
\(1-z^s\ge1-e^{-1}\),
\[
 \Pr(Y\ge s)\le (1/s+3pw)/(1-e^{-1})
               =O(\epsilon+s^{-1/2}).
\]
This proves the expectation estimate on \(V_s\). Opening an
edge either joins two small components, moves just one small
component into a large one, or leaves \(V_s\) unchanged. Its
change is at most \(2s\), also for closing the edge. Apply the
bounded-differences argument of Theorem 3. This proves (5).
\(\square\)

**Stronger at and below criticality.** A second-moment-free
exploration argument yields exponent \(O(b^{2/3+\eta})\) with
polynomial failure for every fixed \(0<\eta<1/3\). At \(p=1/2\)
use \(s=\lceil b^{2/3+\eta}\rceil\). A component reaching this
size contributes at least \(s\) to \(V_s\), so its existence
has probability at most \(O(b/s^{3/2})=O(b^{-3\eta/2})\).
For \(p\le1/2-\delta\) with constant \(\delta>0\), the
algorithm is polynomial time with high probability. To see this,
reaching \(s\) vertices needs at least \(s-1\) successes among
the first \(3+2(s-2)\) potential slots. The exponential-moment
estimate in Theorem 3 bounds this by \(\exp(-\Omega_\delta(s))\).
Take \(s\) a sufficiently large multiple of \(\log b\) and
union over roots.

## 4. No decoration at all — a three-colour sum and its precision

Now let **all** lengths be zero. Write \(F,G,D\) for the pair vectors
\((1,1,1,1),(1,1,1,0),(0,1,1,0)\), respectively, in the
order of Section 2. A direct check on left assignments gives
\[
       P_+^{\otimes3}L=F^{\otimes3}-G^{\otimes3}+\tfrac12 D^{\otimes3}.
\]
Indeed any pair 11 satisfies all four clauses, while in the absence
of 11 the only successes are half the one-hot triples after averaging.
Use \(f,g,h=F,G,D\), with left weights \(1,-1,1/2\).
After the final test, their respective row vectors indexed by
demand weight \(0,1,2\) are \((4,2,1),(3,1,0),(2,1,0)\).
For three incident rows \((a_i,b_i,c_i)\) the right weight is
\[
 U=5\prod_i a_i+2z\sum_i b_i\prod_{j\ne i}a_j
                   +4z^3\prod_i b_i+z^6\prod_i c_i .
\]
This follows by enumerating the four even words as in Section 2.
The twist average is the sum over one colour per left vertex of
the product of all left and right weights. Multiplicities of edges
are retained. At \(z=1\) the table is

| triple | fff | ffg | ffh | fgg | fgh | fhh | ggg | ggh | ghh | hhh |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(U\) |545|384|272|272|192|136|193|136|96|68|
| \(v_2(U)\) |0|7|4|4|6|3|0|3|5|2|

Call a right site dirty unless all its neighbours are \(f\) or all
are \(g\). If there are \(a\) dirty sites, \(j\) vertices of
colour \(h\), and \(l\) incidences of \(h\) at a site, then
\(\sum l=3j\), \(j\le a\). Thus each summand is an integer of
valuation at least \(2a-j\ge a\), **including** the denominators.
With no \(h\), the bound improves to \(4a\).

**Theorem 5.** Suppose every set \(S\) of at most half the left
vertices has at least \(\delta |S|\) right neighbours also meeting
its complement, for a fixed \(\delta>0\). For an integer \(p\ge1\)
the exact number of solutions modulo \(2^p\), for all twists,
can be computed in polynomial space and
\(\operatorname{poly}(b)2^{O(p/\delta)}\) time (take \(\delta\le1\)).
There is no enumeration of the locations of \(p\) scattered defects.
In particular this gives the \(11/20\) exponent for the lowest
\(O(b/(\log b)^{11/20})\) bits. The expansion assumption is implied
by left vertex expansion \(1+\delta\), since fully internal right
neighbours number at most \(|S|\).

**Proof.** If neither \(f\) nor \(g\) has a strict majority and
\(a<p\), expansion applied to each of their colour classes gives
\(b\le 2a/\delta+a\). When \(p\ge\delta b/3\) enumerate directly.
Otherwise each contributing configuration has a unique majority
\(c=f\) or \(g\) with at most \(q=\lfloor(p-1)/\delta\rfloor<b/2\)
deviations, by expansion on the deviations. For measured \(\delta>1\)
use the cutoff \(\delta b/(2+\delta)\) in place of \(\delta b/3\)
in this argument. For each choice of \(c\)
sum **all** terms with at most \(q\) deviations, then reduce the
integer sum modulo \(2^p\). Terms with higher valuation do no harm.
Add the alternating correction of Theorem 1.

Here are details of how to avoid a binomial cost. Draw an auxiliary
graph on the left, joining distinct vertices sharing a right neighbour.
It has degree at most six. Divide by the nonzero all-\(c\) weight.
For \(A\) on the left, form the polynomial \(P_A(x)\) by summing
normalized weights, allowing deviations only in \(A\), marking each
by \(x\). Its constant coefficient is one. Disconnected \(A\) factor
over their components since no right site sees two components.
In \(\mathbb Q[x]/(x^{q+1})\), compute
\[
 \log P_V=\sum_{\substack{S\subseteq V\text{ connected}\\1\le |S|\le q}}
     \sum_{A\subseteq S}(-1)^{|S|-|A|}\log P_A .                 \tag{6}
\]
Indeed inversion over all subsets is exact. A disconnected set
contributes zero by additivity. Each degree-\(i\) term of the formal
log uses a union of at most \(i\) deviating vertices, and vanishes
under inversion on any larger set. Exponentiate and undo the normalization.
All series operations precede modular reduction.

Enumerate connected sets of size \(s\) by walks of length \(2s-2\)
starting at a root, keeping only the canonical depth-first traversal
of the induced set with its smallest root and sorted neighbours.
This uses at most \(b6^{2s-2}\) walks. The inner sum and its colour
enumerations cost \(4^s\) times polynomial work. Denominators in
normalized degree-\(i\) terms divide the \(i\)-th power of the absolute
ground weight by integrality. Truncated logs introduce at most a
further \(q!\) and exponentiation at most \((q!)^{q+1}\) overall
in addition to powers of the ground weight. Bit lengths stay polynomial
by these common denominators and the elementary product bound. This
proves the claim. \(\square\)

Only the **scalar at one** uses this valuation table. For example
the constant term of \(U(g,g,g)\) is 135. Changing \(z\) or lifting
the truncation to full counting precision needs separate control.
