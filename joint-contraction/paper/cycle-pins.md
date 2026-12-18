# Deform a matching and retain the exact cycle responses

The [previous construction](paired-requests.md) deformed every
incidence and moved the local responses after expansion. Here we
make a different choice of the polynomial *before* interpolation.
All the retained cycles are Boolean, even at nonzero interpolation
points. This permits cancellation before communication. We keep
the original question of the total count at full precision.

Use a simple cubic bipartite incidence graph with \(n\) clauses,
\(n\) variables, arbitrary forbidden words and \(M=6n\) subdivision
ports. Put \(R=\log_2 M,\ u=\lfloor\sqrt{R/64}\rfloor,\ r=2^u,\)
\(a=2u,\ L=2^a\), and
\[
        b=M/R^{1/20},\qquad h=\lfloor b/\log_2 R\rfloor .
\]
All running times below use polynomial space. These are mathematical
arguments with independent finite checks outside Lean.

## 1. One active row for six original ports

Choose a perfect matching by the cubic Hall argument. Contract every
Eq2 bit into its variable. Retain the other two occurrences per variable
as ordinary Boolean tests. On each alternating cycle label the variables
in cyclic order, with clause \(i\) on variables \(i,i+1\), using the
local cyclic successor. Call the forbidden pair \((a_i,b_i)\), the
matching variable \(\pi i\), and its forbidden bit \(c_i\). The matching
is a bijection from clause indices to variable indices. Only its clause
ends will be deformed.

For a packet containing this matching, write
\[
 f_i=\sum_y W_{x_i y}(T)X_{\pi j(y)},\quad
 m_i=1-c_i+(2c_i-1)f_i,\quad
 D_i=[X_i=a_i][X_{i+1}=b_i].
\]
Use only real slots \(y\) and let \(j(y)\) be the clause in that slot.
Use the same [Cauchy matrix](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
and common disc parameter \(T=t+2Lz\) as before. Then
\[
 Z(T,v)=\sum_{X\in\{0,1\}^n}\prod_{i=1}^n(1-v D_i m_i).        \tag{1}
\]
The degree in \(T\) is at most \(n(2L-1)\), including each coefficient
of \(v\). The required count is \(Z(0,1)\), since \(W(0)=I\).
At a retained shift the row integrality lemma applies verbatim.
There is no factor \(2^{-n}\) or other normalization in (1).

**Lemma 1.** A single deterministic legal packing of the active edges
works for all shifts. It permits both the original symbol solver on
the active packets and a solver on polynomially many groups, with
no need to transmit the whole cycles. The latter has \(O(M^{1/5})\)
groups of \(O(M^{4/5})\) owners, and every packet has just one
ordered pair of such groups. At most \(O(M^{17/25})\) cycle edges
need be exposed. One can compute any layer restricted to total
minimum difference charge below \(nD/R^{3/5}\), where \(D=L/2^{v_2(t)}\),
at time \(2^{O(M/R^{11/20})}\). This applies also to the full
low-charge part of (1).

**Proof.** Split and bundle cycles into elementary batches of
\(O(M^{8/25})\) owners as in [paired requests, Lemma 1](paired-requests.md),
then combine into the indicated larger groups. Keep one common
full word per elementary batch. The cut cycle bits are guessed
globally, checking consistency at their owner. For matching edges
within one elementary batch use the diagonal support, and for edges
between different batches the full support. Separate these pools
by ordered pair of larger groups. The same sum of squared deviations
argument with independent full words per elementary batch gives
\(O(M^{1+8/25})\) total potential. In particular a pair of edges
on the same two batches may be fully correlated, but only
\(O(M^{8/25})\) other edges share a seed with any edge. The two
supports are swap invariant. Rounding to the class maximum times
whole packets as there costs
\[
 O\left(r^{2a}(M^{2/5}L+M^{1/5}M^{33/50})\right)=o(n).
\]
Padded symbol loads are \((n+o(n))/r\) on both shores.
The cycle wires are stationary and need no slots. Uncut wires
are local at every level. After the cut guesses each symbol sees
only \(O(n/r)\) owners because every owner has one active port.

Use the two-channel split of [alternating reads, Corollary 9](alternating-reads.md)
on the matching with integer index weights and mark \(v\) if desired.
Each clause at a fixed local assignment has an affine factor in its
one active row. The same coefficient extraction thus costs
\(O((n/L)\log M+(n/D)\log M+n/R^{3/10})\) bits, plus polynomially
many degree choices per group, and the same incident bounds.
The symbol solver of [joint contraction](joint-contraction.md)
gives the asserted exponent. Here the charge is zero on local reads
and the minimum of the two finite-difference indices on crossing
reads. An arbitrary extra test would need a separate locality
argument. The source tapered recovery uses active size \(n\),
so applies for example at precision
\(P_t=n+1+8\lceil3n/u\rceil D+8n(a+1)\). \(\square\)

## 2. Exact cancellation at the cycle

For a set \(S\) of chosen clauses in the expansion of (1), let
\(s_i=[i\in S]\). At variable \(j\) the incoming requirements are
\(b_{j-1}\) if \(s_{j-1}=1\) and \(a_j\) if \(s_j=1\).
Discard a conflict. Write \(p_j=*\) for no requirement and
\(p_j=0,1\) for the common required value otherwise. Let \(F(S)\)
be the number of stars. Then
\[
 [(-v)^k]Z=\sum_{\substack{|S|=k\\ \text{no conflict}}}
      \prod_{\text{packets }P}
      \sum_{\substack{X\text{ on }\pi P\\ X\text{ extends }p}}
                 \prod_{i\in P\cap S}m_i(X).                   \tag{2}
\]
Here the left side denotes the coefficient in the variable \(-v\).
Every variable belongs to exactly one matching packet. Thus all
repeat reads, whether they hit a free or pinned variable, use the
same bit inside the indicated sum. The single shared scalar \(z\)
and charge marker can be kept inside each factor. This is also a
cancellation proof in signs. With \(\xi=2X-1\), the two opposed
pins have product \((1+\xi)(1-\xi)/4=0\), and a repeated equal
pin reduces to one copy. Summing the odd part at a free bit gives
zero. No division is needed in (2).

A second useful identity at the original counting point uses an
edge subset \(H\) of the unsubdivided graph. At every variable
require even degree in \(H\), so degree zero or two. Write
\(\eta_e=2b_e-1\) for each forbidden bit and let \(e_0(H)\) count
clauses of degree zero. Expanding \(8-\prod_{e\ni i}(1+\eta_e\xi_e)\)
at each clause, with all occurrences of a variable using the same
sign, gives
\[
  4^n Z(0,1)=(-1)^n\!\!\sum_{H:\,\partial_V H=0}
                 (-7)^{e_0(H)}\prod_{e\in H}\eta_e .            \tag{3}
\]
Fix also the parities on the clause side. Expand each empty bonus
as \(1-8[\deg_H i=0]\). For a chosen set \(A\) taking the second
term, delete its edges, requiring even prescribed parity there.
The signed sum on the remaining graph is zero if the boundary
system is inconsistent or any cycle has sign product \(-1\).
Otherwise it is the sign of one solution times
\(2^{|E'|-|V'|+\#\mathrm{components}}\), keeping isolated vertices.
Indeed differences of solutions are binary cycles, and addition of
a negative cycle is a sign-reversing involution. If all cycles are
positive every solution has the same sign. With clause parities
summed freely this becomes exactly the condition that all remaining
signs agree at each variable, independently. Formula (2) retains
these cancellations on the stationary wires even after deformation.
Equation (3) alone still requires handling the deleted sets.

## 3. The cost of disagreement with the reference pins

Use the polynomially many groups of Lemma 1. Give each active
packet a public reference \(\rho\) on its variable slots, with
alphabet \(\{0,1,*\}\). For each packet the source knows its
actual \(p\), the target knows the clause mask \(S\). This requires
only the two neighboring clause choices per cycle variable. At the
cuts guess those choices, checking them at their owner. Let
\[
 d_P=\operatorname{dist}(p,\rho),\qquad
 e_P=\operatorname{dist}(S_P,\sigma_P),\qquad l_P=|P|.
\]
A star denotes a summation over **one** Boolean coordinate shared
by all rows in the packet. For a fixed list length define
\(c(l,d)=\lceil\log_2\binom ld\rceil\).

**Theorem 2.** At every Taylor order, every matching charge and the
full prescribed precision, one can compute the sum in (2) with
\[
   \sum_P\min\{c(l_P,d_P)+d_P,\ c(l_P,e_P)\}\le b               \tag{4}
\]
in time \(2^{O(M/R^{11/20})}\). Internal packets may be free.
Each reference may be selected from its own polynomial-size list
by a deterministic nearest choice. In particular this handles
all orders with at most \(h\) total pin errors, with no restriction
on the entropy of \(S\) or on its size. A constant multiplier on
\(b\) is harmless.

**Proof.** Guess distances, reference indices and tie-resolved
directions, at cost \(O((n/L)\log M)\) bits. Each end checks its
own test. A ternary substitution needs its position and one bit.
On receiving either full list the receiving group evaluates the
packet sum on the right of (2), streaming all free bits, once.
The other group inserts no copy of this factor. Conflict checks,
the sign and the size of \(S\) are handled at their original owners.
In particular no independent-copy correction is needed on a star.
One may use the row charge mark inside each \(m_i\), keeping its
deterministic expansion before the sum over assignments. Allocate
its degree, the Taylor degree and size by group. This all costs
polynomial arithmetic per assignment and packet. Every incident
degree is \(O(M^{4/5})\) and entry cost is \(2^{O(M^{4/5})}\)
up to polynomial factors. The digit reduction and inner solver of
[hidden sum, Proposition 1](hidden-sum.md) on \(O(b)\) bits finish
the proof. The last claim uses \(\prod\binom{l_P}{d_P}\le
\binom n{\sum d_P}\). \(\square\)

A more powerful form uses the cycle only at the source and does not
guess an entire reference-pin list in the middle.

**Theorem 3 (integrate all hidden pins).** Label each packet with
one of two evaluation rules *before* summation. The first uses (4).
For the second specify any reference bit \(r_j\) at each variable.
Write
\[
 X_j=r_j+(1-2r_j)Y_j,\qquad
 m_i=\bar m_i+\sum_j K_{ij}Y_j                                 \tag{5}
\]
with the actual signed row coefficients and baseline at \(r\).
For each selected-row product take its multilinear expansion on the
Boolean cube in the \(Y\)'s. Let \(U_P\) be the support of a term
in this expansion. It is a union, not a list of independent reads.
Then the whole sum at all degrees in \(v,z\) and charge, subject
to the combined budget \(b\) for (4) on the first packets and
\(\sum c(l_P,|U_P|)\) on the second, fits the same time. Moreover,
on a second packet one may choose the cheaper of sending \(S_P\)
and \(U_P\) separately per profile. All three options including
the pin code can be used simultaneously if a single common
expansion (5) is used throughout, with the profile including
\(|U_P|\) and both distances.

**Proof.** The coefficient on a requested set \(U\) is
\[
    q(S,U)=\sum_{B\subseteq U}(-1)^{|U|-|B|}
           \prod_{i\in S}(\bar m_i+\sum_{j\in B}K_{ij}).
\]
At the variable end let \(T=\{j:p_j=*\}\) and
\(A=\{j:p_j=r_j\}\). Summing the monomial over the permitted
assignments gives exactly
\[
             [U\cap A=\varnothing]\,2^{|T\setminus U|}.        \tag{6}
\]
If \(U\) is sent these two expressions belong at opposite ends.
If \(S\) or \(p\) is sent, sum their product over the prescribed
sizes of \(U\) at the receiving end. The proof of Theorem 2
applies. Formula (6) kills any union requesting even one pinned
reference slot. It also saves a power of two for every unused
free slot, without replacement of the true assignment law.
For any fixed \(S,p\), at most \(l_P-|A|\) slots can be requested,
regardless of the number of matching reads. \(\square\)

### A dense family where the pin records disappear

Take the two cycle requirements at every variable equal to zero.
Every cycle mask with no two consecutive omissions forces all bits
to zero. The number of masks is exponential, including masks of
middle density. For example, on cycles of length divisible by four
choose independently between 1101 and 1011 on each four-clause
block. Both masks start and end with one. This gives \(2^{n/4}\)
possible choices of size \(3n/4\) for every matching permutation.
For this class only the empty union remains with reference zero.
At matching forbidden bit one the selected product then vanishes.
For a more informative example pin everything to **one** instead
and forbid one also at each matching port. The full class now
has value
\[
   \prod_{\text{blocks }(i,j,k,l)}
                 (-v)^3\, f_i({\bf1})f_l({\bf1})
                          \big(f_j({\bf1})+f_k({\bf1})\big).
\]
At zero this contributes \((-v)^{3n/4}2^{n/4}\).
The whole family with isolated omissions is computable by a
two-state transfer around each cycle using the actual row sums.
The next step eliminates the redundant masks even when there are
linearly many unpinned variables.

## 4. Sum every witness of the same pin word

Now set \(v=1\). Define \(q_i=1-m_i\), the actual matching
success factor. The following is an identity in the full deformed
polynomial. Keep the pin words \(p\) of (2) and write \(W(p)\)
for the non-star sites. Call a cycle edge eligible when its two
pins are exactly its forbidden pair. All other edges are unavailable.
Then
\[
 Z(T,1)=\sum_{p}\ \sum_{X\text{ extends }p}
       \sum_{A\subseteq E_{\rm elig}(p)} \gamma(p,A)
                         \prod_{i\in A} q_i(X),                 \tag{7}
\]
where
\[
 \gamma(p,A)=\!\!\sum_{\substack{S\subseteq E_{\rm elig}(p),\
             A\subseteq S\\ V(S)=W(p)}} (-1)^{|S|-|A|}.         \tag{8}
\]
Indeed every chosen clause contributes \(-m_i=q_i-1\).
Thus \(S\) must cover the pins exactly, and \(A\) specifies the
success factors retained. A single \(p,A\) sums *all* other
choices, without testing the bits of the matching on those rows.
In particular this computation never needs to send \(S\).

**Theorem 4 (period-three cancellation, arbitrary signs).**
Let \(G\) be the eligible graph on all pins, \(C=V(A)\), and
\(H=G-N_G[C]\), deleting the closed neighbourhood. Then
\[
 \gamma(p,A)=[E(G[C])=A]\,(-1)^{|W(p)|-|C|} I_H(-1).          \tag{9}
\]
Here \(I_H(x)=\sum_{I\ {\rm independent}}x^{|I|}\).
Parallel edges are retained in the equality test.

**Proof.** Sum over \(S=A\cup B\). For the vertices still requiring
coverage expand the condition that none is uncovered. For a subset
\(D\subseteq W(p)\setminus C\) required to be uncovered, summing
the signed choices of \(B\) gives zero unless every optional edge
meets \(D\), when it gives one. Thus
\(W(p)\setminus D=C\cup I\) contains no optional edge. This is
impossible if an optional edge lies inside \(C\). Otherwise it says
precisely that \(I\) is an independent subset of \(H\).
The sign of the summand is \((-1)^{|W(p)|-|C|-|I|}\).
This proves (9). \(\square\)

In particular a retained set is **forced by its endpoints**. Two
chosen edges separated by a single unchosen eligible edge cancel.
The residual graph consists of paths and cycles. The value on a
path of \(l\) vertices, including \(l=0\), is given by
\[
       P_0=1,\quad P_1=0,\quad P_l=P_{l-1}-P_{l-2},
       \qquad (P_0,\ldots,P_5)=(1,0,-1,-1,0,1).
\]
Thus any path of length \(1\bmod 3\) in **vertices** annihilates
the entire term, independently of all matching coefficients.
On a cycle of \(l\ge3\) vertices the factor is
\(P_{l-1}-P_{l-3}\) by conditioning on one vertex, and the
two-vertex doubled edge gives \(-1\). For example a four-vertex
isolated eligible path with \(A=\varnothing\) has just two covers,
of opposite signs. The zero holds at all precisions. These tests
must precede any truncation depending on the omitted cover \(S\).

**An exact interface after cancellation.** The source group of a
matching packet knows \(p\) on its columns and the target group
knows \(A\) on its rows. Evaluate (9) on the cycle groups. Even
if a cycle was split, this needs only constantly many bits per cut.
For example carry \(p\), the incident \(A\) bits and membership
in \(I\) across the cuts, checking the sign and independence in
(9) locally. Equivalently use the signed cover sum (8) inside the
groups. For a packet the remaining interaction is
\[
        B_P(A,p)=\sum_{X\text{ extends }p}\prod_{i\in A}q_i(X).
\]
Use Theorems 2 and 3 with \(A,q\) instead of \(S,m\). Packet
profiles can include a mark for \(|A|\). Charge on nonconstant
terms is unchanged under this substitution if applied linearly
before the expansion, with the constant one unmarked.
A filter involving \(S\) cannot be added without returning to (8).

## 5. Eliminate the pin words as well

For a fixed assignment in (7), keep the selected success rows \(A\)
and sum **all** pins and optional edges. Any optional row \(i\notin A\)
with \(D_i=1\) cancels the contribution. In fact
\[
 \sum_{p:\,X\ {\rm extends}\ p}\gamma(p,A)
   =[\,A=\{i:D_i(X)=1\}\,].                                   \tag{10}
\]
Use zero for an ineligible \(A\). To prove it, for each \(S\)
with \(A\subseteq S\subseteq D(X)\) the pin word is determined
uniquely, and the remaining sum is \((1-1)^{|D(X)\setminus A|}\).
This recovers the demand representation of [exterior completion,
Section 8](exterior-completion.md) with a *deformed* final input.
Thus bounding \(|A|\) alone runs into a known issue. A different
basis lets us sum the unmarked stretches without prescribing \(A\).

In (5) choose \(r\) freely. Put
\[
  L_i=1-D_i\bar m_i,\qquad
  B_i=-D_i,\qquad
  Z_i=\sum_j K_{ij}Y_j.
\]
Choose a subset \(S\) of rows taking \(B_i Z_i\), and reduce the
product of the \(Z_i\) in each packet on the Boolean cube to the
union \(U\) in the variable order. Write \(Q(S,U)\) for the
product of these pure linear coefficients. The entire remaining
assignment sum is
\[
 H(S,U)=\prod_{\rm cycles}\operatorname{tr}\prod_{i\ {\rm cyclic}}
 \left(
   {\rm diag}([0\ne r_i],[1\ne r_i])^{[i\in U]}
   \begin{cases}
    -e_{a_i}e_{b_i}^{\mathsf T},&i\in S,\\
    {\bf1}{\bf1}^{\mathsf T}-\bar m_i e_{a_i}e_{b_i}^{\mathsf T},
        &i\notin S .
   \end{cases}\right).                                       \tag{11}
\]
In the diagonal factor \(r_i\) indexes the physical variable,
regardless of which packet requested it. The empty exponent means
identity. Then \(Z(T,1)=\sum_{S,U}Q(S,U)H(S,U)\). This follows by
expanding the two-state trace in the variables \(X_i\), with no
approximation at repeated requests. A position in \(S\) fixes both
adjacent state indices, and one in \(U\) fixes its own index.
Only the gaps between fixed states require matrix multiplication.
This permits a special case that does not require a reference
description of **either** mask.

## 6. A full-precision band controlled by changes on cycles

Choose the reference at the variable indexed by \(i\) to be \(r_i=a_i\).
A nonzero term of (11) must satisfy
\[
 s_i+u_i\le 1,\qquad d=n-|S|-|U|=\#\{i:s_i=u_i=0\}\ge0.        \tag{12}
\]
Here \(u_i=[i\in U]\). At a selected row \(i-1\) the next variable
has to equal \(b_{i-1}\). Consequently
\[
 s_{i-1}=1,\quad s_i+u_i=1
       \quad\Longrightarrow\quad s_i=[b_{i-1}=a_i].           \tag{13}
\]
Set \(c_0=\#\{i:b_{i-1}\ne a_i\}\), and let \(k_0\) be the number
of cycles on which all these comparisons agree. The number of
transitions \(1\to0\) in \(S\) is at most \(d+c_0\), as is the
number of reverse transitions. On an all-agree cycle with no defect
the entire cycle has one bit. Importantly, this last bit can be
shared by all packets touching the cycle, but is not necessarily
local to one matching packet.

**Proposition 5.** Write \(h'=\lfloor M/(R^{11/20}\log R)\rfloor\).
At any retained centre the complete (11) sum with
\(d+c_0\le h'\) and \(k_0\le M/R^{11/20}\) is computable within
the target time at every Taylor order, with the same choice of
packing for all centres. One may replace \(c_0\) by the number
of disagreeing indices whose preceding row is selected.

**Proof.** Encode \(S,U\) globally by the transition set, the
orientation of a transition per nonconstant cycle, a bit on each
all-agree constant cycle and the defects. Constant one is impossible
on a disagreeing cycle by the opposed requirements. This description
takes \(O(k_0+(h'+1)\log(2+n/(h'+1)))\) bits. Check the
conditions on decoding and evaluate (11) and the packet coefficients
directly, using at most \(2^{O(L\log M)}\) work per packet.
The bound follows by enumeration. In particular no free fan-out
of a constant cycle bit to many packets is assumed. \(\square\)

## 7. At the counting point the two lists become one

At \(T=0\) we have \(U=\pi S\) exactly. In particular
\(d=n-2|S|\). Give \(s\) a spin at every cycle site.
The matching asks for opposite spins at \(i,\pi i\).
A nonzero term has no 11 pair there and exactly \(d\) violations,
all 00. A second list compares consecutive sites around each cycle.
Write \(g(S)=\sum_{i:b_{i-1}\ne a_i}s_{i-1}\).
By (13) there are at most \(2(d+g(S))\) changes. The following
statement does not require any bound on the number of cycles.

**Theorem 6.** For arbitrary forbidden bits and any perfect matching,
all integer layers of (11) at zero with \(d+g(S)\le H\), separated
by both indices, can be computed with time exponent
\[
 O\left(\log(2+n)+
 \frac{n^{7/8}+(H+1)\log^2(2+n/(H+1))}{\sqrt{\log(2+n)}}\right)
                                                                    \tag{14}
\]
for \(0\le H\le n\). This includes the entire band \(0\le d\le H\)
when \(b_{i-1}=a_i\) everywhere, with arbitrary matching signs.
In general it includes \(0\le d\le H-c_0\).
Thus the target holds up to \(H=O(M/(R^{1/20}(\log R)^2))\).
This is a signed contribution, not a partition of satisfying
assignments into positive classes.

**Proof.** Use the two physical lists just described as a signed
comparison graph. It has bounded degree even with parallel edges.
Work componentwise. Use the exact nested test of [multiscale filter,
Lemmas 1, 2 and 5](multiscale-filter.md) with \(k=3H\).
For clarity the property used is that on words passing the
spanning-tree check of at most \(k\) violations, each successively
halved comparison graph \(G_{i+1}\subseteq G_i\) satisfies
\[
     K_{i+1}\le k\ \Longrightarrow\ K_i\le 17\cdot256\,k ,
\]
where \(K_i\) counts unweighted violations of actual comparisons.
The last graph has \(O(k+1)\) edges. The product of its exact test
and the binomial inversions of degree \(17\cdot256\,k\) of the
other tests equals \([K_0\le k]\), by the last failing level.
All potentially nonzero terms of the specified layers pass.

Use a spanning tree including all but one edge of each cycle.
Form connected bins as in that proof, of size \(O(n^{3/4})\)
with \(O(n^{1/4})\) cuts including closing edges. Retain both
matrix indices on each cut of the ordered products. At site \(i\)
in (11) the only distant argument is \(u_i=s_{\pi^{-1}i}\).
Use the matrix with \(u_i=1-s_i\), plus its difference from that
matrix evaluated at the actual \(u_i\) (actual minus baseline).
Expand by the ordered product rule through \(k\) differences.
Each nonzero difference needs a matching violation. On passing
words the expansion is exact, on failing words the entire
truncation is killed by the test. This includes words on which
the exact trace would vanish for reasons not seen by the filter.
The scalar coefficient of \(Z_i\) at zero is the local sign
\((2c_i-1)(1-2r_{\pi i})\), already public. Count \(g(S)\) and
size by local subtotals. The digit and subset accounting of
[the same note, Theorem 6](multiscale-filter.md) now gives (14):
there are \(O(\log(2+n/(H+1)))\) lists of \(O(H+1)\) marked
comparisons or differences and bounded degree per level.
All weights have polynomial bit size before cancellation.
For multiple components convolve the two nonnegative indices
of nonzero terms. Components of size below \(\sqrt n\) can be
enumerated, others have comparable logarithm. \(\square\)

### What happens exactly at saturation?

At \(d=0\) every variable is forced by its own \(s_i\). Use
\(x_i=a_i\) for \(s_i=1\), and \(x_i=1-a_i\) otherwise.
One must have \(s_{\pi i}=1-s_i\). For \(s_i=1\), require
\(s_{i+1}=[b_i=a_{i+1}]\). At \(s_i=0\) the original two-cycle
test is automatically false since \(x_i\ne a_i\). Thus the
remaining weight is just
\[
       \prod_{i:s_i=1} -(2c_i-1)(1-2a_{\pi i}).               \tag{15}
\]
When every comparison agrees, the spin is constant on each cycle
and the matching flips it. So this layer is zero on a nonbipartite
quotient of the cycles, and otherwise a product over components of
the sums of the two weights (15), in polynomial time.

There is a subtle simplification for **arbitrary** signs at \(d=0\).
Each orbit of \(\pi\) must be even, with one phase bit. Every
implication from \(s_i=1\) to the prescribed \(s_{i+1}\)
becomes a binary clause on these bits. A general conjunction of
these clauses is not automatically easy to count. The balanced
number of ones, however, allows a sharper reduction, given next.

## 8. The saturated layer can equal a complete cubic count

**Theorem 7.** Given any simple graph \(G=(V,E)\) and weights
\(\lambda_v\in\{1,-1\}\), one can realize
\[
             \sum_{I\text{ independent}}\prod_{v\in I}\lambda_v
\]
as the **single** \(d=0\) layer of (11) at zero on a simple cubic
formula with at most \(4|E|+4|V|\) variables. Conversely this layer
always reduces to a signed binary constraint sum on at most \(n/2\)
bits by (15). If \(G\) is connected and nonempty the constructed
incidence graph is connected.

**Proof.** For vertex \(v\) of degree \(d_v\) make \(m_v=d_v+2\)
positive sites and \(m_v\) negative sites. Let \(\pi\) permute these
sites in one cycle alternating positive and negative. Thus on the
saturated layer the positive sites all have bit \(x_v\), and the
negative sites all have bit \(1-x_v\). These names concern phases,
not literal polarity. Assign one distinct positive site to each
incident edge. The cycle successor permutation \(\tau\), previously
denoted \(i\mapsto i+1\), interchanges the two positive sites of
each graph edge. At every vertex interchange the two spare positive
sites, and cycle the negative sites in their own order. No successor
is a fixed point or a matching neighbour. Clause \(i\) uses exactly
\(i,\tau i,\pi i\), three distinct variables. The permutations give
each variable exactly three occurrences. The matching and the
identity connect all sites of a vertex and each graph edge links
the corresponding sets.

Set \(a_i=0\). Set \(b_i=1\) on graph-edge sites and zero elsewhere.
The implication above forbids two adjacent vertices both having
\(x=1\), with no other constraint. Set all \(c_i=0\) except at one
positive site per negative-weight vertex, where \(c_i=1\).
The factor in (15) is then \(\lambda_v^{x_v}\) per vertex.
There is exactly one forced physical assignment for each phase
choice. The total size is \(2\sum_v(d_v+2)\). \(\square\)

**Corollary 8 (one query, linear size).** The full number of
solutions of any simple cubic input with \(N\) variables is exactly
the saturated layer of another simple cubic input with \(40N\)
variables. No subtraction between queries, interpolation in signs,
or division by a nonunit is required.

Build two truth vertices of weight one for each original variable,
join them, and add a weight \(-1\) vertex adjacent to both.
Add a weight \(-1\) vertex for each clause adjacent to the three
truth vertices that would satisfy its literals. All auxiliary
vertices are mutually nonadjacent. After fixing an independent set
on the truth vertices, an available auxiliary vertex cancels the
sum by \(1-1=0\). Survival requires exactly one truth choice per
variable and at least one satisfying choice per clause. The graph
has \(4N\) vertices and \(6N\) edges. Apply Theorem 7. For connected
inputs this preserves connectivity. In fact the construction gives
\(\pi\)-orbits of length at most 14 since the graph degrees are
at most five. The stationary cycles have length at most seven
in clause units.

**Theorem 9 (uniform orbits, \(12N\) variables).** In Corollary 8
one can use \(12N\) variables, only six-cycles of \(\pi\), only
two- and three-cycles of \(\tau\), all \(a_i=0\), and exactly
\(N\) indices with \(c_i=1\).

Use one phase bit \(x\) for each original variable and one auxiliary
phase bit \(y\) for each original clause. Use six sites per bit,
numbered \(0,\ldots,5\) cyclically under \(\pi\), with \(s_i\)
the phase on even sites and its complement on odd sites. For
each literal reserve one even site of its clause and one site of
its variable whose spin is one precisely when the literal is
satisfied. There are three sites of either polarity, enough since
there are three occurrences. Pair these two sites by a transposition
of \(\tau\), with \(b_i=1\) on both. This gives the single
restriction that a selected clause phase cannot have a satisfied
literal.

The three unused sites in each orbit are linked in a directed
triangle. In an all-equal triple link them in any cyclic order.
In a mixed triple one can reserve the unused sites as
\(j,j+3,j+1\) in that order modulo six, choosing the parity of
\(j\) to be the minority parity among unused sites. None of these
successor steps is \(+1\bmod 6\). Set \(b_i=0\) if the successor
has the same parity and one otherwise. Every triangle implication
is now automatic. This completes two permutations with \(i,\pi i,
\tau i\) always distinct. Set \(c_i=1\) on one even site of every
clause orbit only. Equation (15) gives \((-1)^{\sum y}\).
For each truth assignment every satisfied clause has \(y=0\),
while an unsatisfied one sums to \(1-1=0\) independently. This
proves the claim, including connectivity for connected inputs.

**Theorem 10 (four sites suffice).** The reduction in Theorem 9
can use \(8N\) variables and exclusively four-cycles of \(\pi\),
if the lengths of the stationary cycles are unrestricted.

In the input choose a perfect matching by Hall. At every original
variable and clause use a four-cycle of \(\pi\) carrying a phase
on the even sites and its complement on the odd sites, as above.
Direct the perfect matching from variables to clauses. Direct the
other two incidence edges from clauses to variables. Add a second
outgoing edge at every variable along the perfect matching.
Thus every vertex has two entering and two leaving edges.
We need both outgoing sites at each variable to carry the
satisfying literal. Use both even sites if the satisfying bit is
one, both odd otherwise. Use both even sites at each clause.

For each vertex assign the two external outgoing arcs of \(\tau\)
to the two sites just specified. Each of its other two sites
points to its antipode under \(\pi\), with \(b_i=0\), imposing
no constraint. The two remaining heads at every vertex are exactly
the two external sites. Assign the two incoming arcs bijectively
to them in either order. No arc points to itself or its immediate
\(\pi\) successor. For an external arc choose \(b_i\) to forbid
the target phase representing satisfaction at a variable or
selection at a clause, when the tail spin is one. This is possible
because the target spin is either its phase or its complement.
At a variable tail the duplicate arc repeats the same prohibition
and has no effect on its truth value. The sign \((-1)^{\sum y}\)
is again realized by one even \(c_i=1\) per clause. This proves
the count identity as in Theorem 9.

There is a further choice avoiding a repeated directed arc.
Orient the complementary cycles consistently, and use the perfect
matching **in both directions**. Every vertex again has indegree
and outdegree two. At a variable its two outgoing literals may
need different phases. Choose two distinct sites of the specified
parities. Send each remaining site to its antipode as before.
Use the two remaining heads independently, with the same rule for
\(b_i\). This variant also permits four sites.

This distinguishes a fixed expansion from an algorithm allowed to
change the matching. It also distinguishes this signed layer from
the whole count of the **new** formula. The corollary shows that
even at exact saturation a universal fast scalar routine for the
specified expansion would already give the requested exponent on
the original cubic inputs. It does not give a lower bound on that
routine. In this reduction the troublesome information is precisely
the set of short-orbit phases, not a long list of deviations.

### A second positive range, independent of the signing

If \(\pi\) has \(j\) orbits, the entire band \(0\le d\le H\)
at zero for arbitrary signs can also be computed in time
\[
      2^{O(j+H\log(2+n/H))}\operatorname{poly}(n)              \tag{16}
\]
with zero entropy cost at \(H=0\). Mark the \(d\) edges of \(\pi\)
with both endpoints zero. On every other edge the spin flips.
Propagate from one bit per orbit, checking closure, the exact
marked pairs, and the original matrices (11). This identifies
each word uniquely. The formula allows the matching to be chosen
after seeing the graph. Theorem 7 uses many short orbits for one
specified choice.

**Open step.** At zero the sum over *all* \(d\), or equivalently
the full signed saturated problem in Corollary 8 on its structured
outputs, remains open at the target time. Away from zero arbitrary
union masks need not follow the permutation \(\pi\). The common
packet matrix and (11) retain those terms exactly. The polynomial
and budget in this note differ from the all-port polynomial, so
one cannot splice interpolation data from the two constructions.

## 9. Shortest possible matching orbits

**Theorem 11.** The complete count of an arbitrary simple cubic
formula on \(N\) variables is a single saturated coefficient at
\(n=8N\) with \(\pi\) a fixed-point-free involution, \(a_i=0\),
and only \(N\) nonzero matching forbidden bits \(c_i\).
The normalized incidence graph is simple and preserves connectivity.
In particular the obstruction of Theorem 10 persists with only
**two** positions per matching orbit.

**Proof.** Take the directed graph of Theorem 10 with two outgoing
and two incoming arcs at each of the \(2N\) logical vertices. The
two outgoing arcs use the same trigger at their tail, either the
satisfying value for the duplicated matching literal or the clause
selection bit. Make two copies of each logical phase, each carried
by a transposition of \(\pi\). Name their spins \(t_1,1-t_1\)
and \(t_2,1-t_2\), so the two \(t\)'s are the triggers.

Use a successor arc from \(1-t_1\) to \(1-t_2\) and vice versa
with \(b=0\). This forces equality of the two copies by the two
implications. Send the two external arcs from \(t_1,t_2\),
one from each, to the two incoming trigger sites at their
respective targets. There is exactly one arc into each site.
Use \(b=1\) to forbid target trigger one, \(b=0\) to forbid
target trigger zero. As in Theorem 10, the target trigger encodes
a truth polarity known in advance, so either literal can be tested.
No successor points to the same transposition. The only nonzero
\(c\)'s are at the first trigger of each clause. The equality
constraints give a unique copy assignment for each logical phase.
All external implications and the product of signs therefore give
exactly the earlier sum. \(\square\)

One can go further on this construction. The equality test of
the two copies is a separate two-cycle of \(\tau\), and on the
trigger sites the directed external graph is Eulerian and connected
when the original input is connected. Choose a single Euler tour
and assign the entering and leaving arc of each visit to the same
trigger site. This makes the remaining successor part **one cycle**.
It is instructive to examine a different decomposition of the same
formula: the union of identity and successor now has many small
components, but only the long cycle connects distinct logical
vertices. A decomposition using the union of successor and matching
can instead be analyzed by switching the two visits at each vertex.

**Theorem 12 (reversing the stationary cycles bypasses that layer).**
For *every* connected input in Theorem 11 one can choose the assignment
of the external heads so that the very same output formula admits
another decomposition in which \(\pi'\) has a single orbit. In that
decomposition the saturated layer is exactly \(+1\) or \(-1\), and the
full band \(0\le d\le h'\) is computable within the target time.

**Proof.** Denote the swap of the two trigger sites at each logical
vertex by \(J\), and the permutation of the trigger sites defined by
the external arcs by \(E\). By a directed Euler tour choose the heads
so that **\(JE\)** is a single cycle: assign each arc to the other
trigger than the one used to leave its head in the tour. This is
possible because the two outgoing triggers have the same meaning,
and \(b_i\) is set accordingly. This prescription replaces the
optional choice making \(E\) itself cyclic. Existence of the tour
follows by starting a closed walk of unused arcs, splicing in
remaining closed walks until all arcs have been used, using balance
and weak connectivity.

Use the old successor port as the first port, the old identity
as the new cycle successor, and retain the old matching as the third
port. Equivalently reindex the variables by \(X'_i=X_{\tau i}\).
The new permutations and forbidden bits are
\[
       \tau'=\tau^{-1},\qquad \pi'=\tau^{-1}\pi,\qquad
       (a'_i,b'_i,c'_i)=(b_i,0,c_i).
\]
This is a change of coordinates on the same constraints. To
avoid confusing the roles, it is the pair of matchings used for
the **alternating spin** that changes. The physical third edges
are unchanged. The square of \(\pi'\) on the trigger sites is
\(E^{-1}J=(JE)^{-1}\), and each step exchanges trigger and
complement sites. Hence there is just one orbit.

At saturation its two possibilities are all triggers selected or
all complements selected. The former is impossible. Every trigger
would require \(b'_i=a'_{\tau' i}\), i.e. zero at the original
predecessor trigger. Some original trigger has \(b_i=1\), for
example every arc from a variable to a clause. The complement
choice satisfies all implications as every complement has \(b=0\).
Its weight (15) is \(\prod_{i\ {\rm trigger}}(1-2b_i)\). Thus it
is a unit sign, with value determined by the input polarities.
Use (16) for the band. \(\square\)

## 10. A change of reference has a simultaneous mixing law

Theorem 12 suggests averaging decompositions. There is an exact
description of what is being averaged. Keep the physical matching
fixed and give the variables any reference \(r\). Put a marker
\(w\) on each term selecting the linear part of (5). Independently
of the cycle orientation the resulting polynomial at zero is
\[
 Z_r(w)=\sum_X\prod_i
    \left(1-D_i(X)\left((1-w)[r_{\pi i}=c_i]
                                +w[X_{\pi i}=c_i]\right)\right).
                                                                    \tag{17}
\]
Since a reference position occurs only once, the polynomial is
multiaffine in the individual reference values. In particular the
uniform average over all \(2^n\) references is exactly
\[
 \sum_X ((1-w)/2)^{f(X)}((1+w)/2)^{g(X)},                      \tag{18}
\]
where \(f\) counts fully violated clauses, and \(g\) counts
clauses with both stationary literals false but the matching one
true. So summing all orientations or references cannot simply
extrapolate the mean from the easiest endpoint layers. At \(w=1\)
all words with \(f>0\) vanish. At \(w=-1\) the analogous statement
uses \(g>0\). Neither evaluation discards a small number of
ordinary monomials in \(w\).

**Proposition 13 (reference changes).** If \(R'\) differs from \(r\) on
a random set of positions chosen by independent flips with
probability \(p\), then
\[
 \mathbb E Z_{R'}(w)=
 \sum_X\prod_i \left(
  1-D_i(X)\big((1-w)((1-2p)[r_{\pi i}=c_i]+p)
                           +w[X_{\pi i}=c_i]\big)\right).
\]
In particular its degree in \(p\) is at most \(n\). This identity
alone does not give recovery from a small fixed number of high
coefficients. A useful invariant goes in the opposite direction:
the coefficient of \(w^j\) as a function on reference bits has
multilinear degree at most \(n\), and the coefficient of any
reference monomial of degree \(k\) has the factor \((1-w)^k\).

**A stronger invariant.** In the transformed polynomial
\(B_r(x)=(1+x)^n Z_r(x/(1+x))\), the coefficient of \(x^j\)
has reference degree at most \(n-j\). Indeed the factors are
\[
 (1-D_i[r_{\pi i}=c_i])+x(1-D_i[X_{\pi i}=c_i]).
\]
Thus the highest coefficient is reference-independent and is
exactly the desired total, whereas \([x^{n-k}]\) needs only
\(k\)-wise independent references for its exact mean. This change
of basis mixes every ordinary degree of \(Z_r\) into the top.
One can see the distinction pointwise: every assignment violating
more than \(k\) clauses gives zero to \([x^{n-k}]\). When \(k=0\)
this is already the full counting test.

There is a useful **partial telescoping rule**. If two references
differ only on a set \(D\), then the difference of their first
\(j+1\) ordinary coefficients summed at \(w=1\) equals the single
coefficient \([w^j]\) of the following sum. Switch positions one
at a time, multiply all other factors of (17) in their current
state, and at the switched position insert
\(-D_i([r'_{\pi i}=c_i]-[r_{\pi i}=c_i])\).
The proof factors \(1-w\) out of each difference and sums the
consecutive coefficient differences. In particular, whenever
two orientations have support through \(n/2\), the difference
in their sums through degree \(n/2-1\) is exactly the negative
of the change of the saturated coefficient. For Theorem 12 this
means that computing just the change in those two partial sums
would itself recover the starting cubic count up to the known sign.
This is the price of changing references in the middle.

## 11. Reproduction and audit scope

From the research root run `python -B experiments/cycle_pins.py`.
The [script](../experiments/cycle_pins.py) writes
[exact results and input hashes](../results/cycle_pins.json).

* All 26,108 eligible-subgraph tests on single cycles of two
  through eight sites compare signed cover enumeration with (9).
  In 4,234 cases at least one cover exists but their sum is zero.
  In a separate test, all 512 signings of the complete three by
  three incidence graph give 7,168 attainable boundary checks of
  the signed-cycle rule in (3), with 4,224 cancellations.
* Six-site fixtures at four numerical evaluations and four signings
  compare direct expansion, actual pins, collected covers and
  transfer products modulo \(2^{112}\). All coefficients in
  \(-v\) are checked for the first two methods, and totals at
  \(v=1\) for all four. These are finite evaluations, not an
  asymptotic precision test.
* The six- and four-site reductions each test 592 original inputs
  against truth tables, enumerating 102,400 phase assignments each.
  The two-site version checks the unreversed layer on four inputs
  and the reversal on all 592. The fixtures use a known identity
  matching and cyclic remaining occurrences. The construction for
  general inputs is proved above.
* For the 24-site fixture with original sign word 73, the original
  three-variable count is 5. The **new** formula has 1,503,831
  solutions before and after reversal. The saturated coefficients
  are 5 and 1. The first 12 coefficients sum to 1,503,826 and
  1,503,830. All 13 coefficients on each side agree between
  ordered trace enumeration (531,441 and 103,682 candidate sets)
  and independent variable elimination of (17) on literal truth
  tables. During testing the trace oracle initially inserted the
  minus sign both in the matrix and the slope. The full-layer
  comparison detected this error in odd degrees. Only the matrix
  now carries the minus sign. Five further four-variable signings
  check the uniform reference average and 5,120 telescoping tests.
