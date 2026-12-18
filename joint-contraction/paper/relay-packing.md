# Exact precision thresholds for Cauchy recovery and simultaneous relay deformations

This note concerns the general Cauchy construction, not only the
eight-entry return table. We use base-two logarithms. The main
reconstruction results are Theorems 3 and 3a, and the directly
usable schedule is (6). The source of the deformation and baseline
schedule is the [quantitative contraction snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex),
especially its lines 174–382. See [joint contraction](joint-contraction.md)
for the inner solver and precision reduction. The following is a
research derivation with finite checks, separate from the Lean paper.

## 1. An exact routing construction

Let a bipartite network have \(M\) Boolean wires. Suppose \(a\) active
coordinates are partitioned into \(k\) bands of \(w\) coordinates each,
\(a=kw\). Give the left and right endpoints labels \(x,y\in[r]^a\).
Replace each wire by a path which, in stage \(j\), changes band \(j\)
from \(x_j\) to \(y_j\). The intermediate words are
\[
        (y_1,\ldots,y_j,x_{j+1},\ldots,x_k).
\]
Wire equality vertices at every step. If needed put two equality
vertices between successive active stages so all active edges point
from the original left color to the original right color. The extra
wire between them remains undeformed. It joins identical words.
Every assignment of the original graph extends uniquely to an
assignment satisfying these equalities. This holds for arbitrary
tensors, signs and repeated incidences.

It is essential to count the **stationary** symbols. If there are
\(r^a\) full words, even one stage needs stock for both its changing
band and its stationary word. The following attempted alternative
illustrates why endpoint consistency is necessary.

Let \(a=kw\) as above. Give each vertex a single word in \([r]^w\)
and repeat it on all \(k\) bands. At stage \(j\) the active pair
is now \(x,y\), while the stationary bands consist of copies of
these same words. A packet that flips individual coordinates inside
band \(j\) cannot in general keep those copies fixed. Even if one
tries to insert independent intermediate words, the first departure
from the repeated word still has to happen. The issue is more general
than this example.

## 2. Unequal packet lengths cost no additional precision on a common grid

Let \(L_j=2^{a_j}\) be the physical packet length in stage \(j\),
and \(L=2^A\ge\max L_j\). Use the polynomial Cauchy kernels of
the [source snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
with their respective lengths but a **single** deformation parameter
\(T\). For every integer \(t\), including those outside the local grid,
every entry at \(T=t+2Lz\) is integral over the two-local rationals.
Indeed the local grid is a complete set of residues modulo \(2L_j\).
Take its representative \(t'\) of \(t\). Substitute
\[
    T=t'+2L_j\left((t-t')/(2L_j)+(L/L_j)z\right)
\]
into the local integral polynomial. There is no extrapolation loss.
For \(i=v_2(t)<a_j\), the crossing argument at coordinate \(i\)
remains valid, since \(v_2(t')=i\). The local numerator divided by
its derivative at zero has content at least \(2^{a_j+1}\), and
the crossing denominator has valuation at most \(i\).

The total degree is at most \(M\sum_j(2L_j-1)\), which is less
than \(4ML\) when the lengths are distinct powers of two.
The ordinary taper may thus use \(2M\) as its size parameter.
This is a real saving over charging \(kM\). However, at a node
of valuation \(i\), the usable size of the crossing tiles of stage
\(j\) is only \(L_j/2^i\). The shared Hermite precision still
charges a multiple of \(ML/(u2^i)\). Even ignoring all stationary
words, the resulting mode estimate loses a factor
\(\sqrt{L/L_j}\) on the early stages. Section 3 gives a quantitative
version which also allows nonuniform tapers.

## 3. A conservation inequality for a common Hermite grid

Let \(S=\sum_j L_j\), \(L=2^A\), and use multiplicities \(q_i\)
on every nonzero point of valuation \(i\). Put \(q_A=0\), so the
point \(-L\) is excluded, and assume
\(\sum_{i<A}2^{-i}q_i\ge MS/L\). This follows if the total
multiplicity exceeds the generic degree bound in Section 2.
At each level choose a responsible stage \(j(i)\), with
\(a_{j(i)}>i\). It suffices to do so when \(q_i>0\).
At other levels put the score below equal to zero. Charge that
stage a group budget \(b_i>0\) in bits, with
\[
               \sum_{i:j(i)=j}b_i\le B .
\]
For example separate unrestricted inventory at a given stage has
this property at \(B=O(\log M)\). We allow this budget even if
the stationary symbols make it impossible to use it all.

For a grid node \(t\) of valuation \(i\), let \(E_t\) be its
Hermite cardinal product as in the source, excluding the power
at \(t\). Define
\[
  h_i=\sum_{l=1}^{A-i} \frac{l}{2^l}(q_i-q_{i+l}),
  \qquad -v_2(E_t(0))=L2^{-i}h_i.
\]
The equality follows by counting residues in the complete grid
as in the source. Use \(P_i\ge L2^{-i}\max(0,h_i)\) for the
precision charged at an active node, and define the squared
cost estimate
\[
             E^2=\max_{i:q_i>0}
                 \frac{M P_i\,2^i}{L_{j(i)} b_i}.
\]
This is the mode estimate squared after the inner solver's
square-root saving. It concerns one interface per level.

**Proposition 1.** Even for nonmonotone multiplicities,
\[
                          E^2\ge M^2/(4B).
\]
Indeed let \(H_i=\max(0,h_i)\). Since the total coefficient
\(\sum_{l=1}^{A-i}l/2^l\) is at least \(1/2\),
\(q_i\le\max_{l>i}q_l+2H_i\). Descending from \(q_A=0\)
gives \(\max_i q_i\le2\sum_i H_i\). The degree budget gives
\(\max_i q_i\ge MS/(2L)\). Since \(H_i=0\) at all inactive
levels,
\[
      MS/(4L)\le\sum_i H_i
         \le \frac{E^2}{ML}\sum_{i:q_i>0} L_{j(i)}b_i
         \le \frac{E^2 SB}{ML}.
\]
This proves the claim. It is a limitation of this particular
sufficient estimate, not a running-time lower bound.

## 4. Precision lower bound even for nonlinear, adaptive reconstruction

There is a stronger obstruction which needs neither a taper nor the
use of any particular recovery formula. We use the exact polynomial
promise in the source Hermite lemma. The unknown scalar polynomial
has degree at most \(N(2L-1)\), \(L=2^A,\ A\ge1\), is integral at
zero and has integral coefficients on every disc \(t+2Lz\) for
integer \(t\). The oracle at level \(0\le i<A\) reveals **all**
coefficients on **every** such disc with \(v_2(t)=i\), modulo
\(2^{p_i}\). Precision zero conveys no information. No disc of
level at least \(A\) is queried. Put \(D_i=L/2^i\).

**Theorem 2.** If
\[
                  2A+\sum_{i<A}p_i/D_i\le N,                \tag{1}
\]
then these data do not determine even the parity at zero. The same
holds for adaptive queries on the transcript where all replies vanish,
with \(p_i\) the maximum precision ever asked on that level.
This applies even if one may evaluate on unramified extensions
inside the stated discs, or inspect arbitrary subsets of the jets.

**Proof.** On the grid \([-L,L)\) put
\[
  R_i(T)=\prod_{v_2(t)=i}(1-T/t),\qquad
  F(T)=\prod_{i<A}R_i(T)^{m_i}.
\]
In the product defining \(R_i\) only grid points are used. For an
integer \(s\) at level \(i\), the content valuation of \(R_j(s+2Lz)\)
is zero for \(j<i\), and \(-(j-i)D_j\) for \(j>i\). The same-level
content valuation is exactly \(2D_i-1\). Indeed, for depth
\(l=1,\ldots,A+1-i\), exactly \(D_i/2^{l-1}\) factors have
\(s-t\) divisible by \(2^{i+l}\). The last such factor has its
valuation capped there by the linear coefficient. Add the counts.
These equalities use additivity of polynomial content valuation,
which follows by multiplying nonzero polynomials modulo two after
removing their contents.

Set the multiplicities in decreasing order of \(i\) by
\[
 m_i=\left\lceil\frac{p_i/D_i+
           \sum_{l=1}^{A-1-i}l2^{-l}m_{i+l}}{2-1/D_i}\right\rceil .
                                                                  \tag{2}
\]
Then every requested polynomial vanishes at its requested precision.
Every disc of level at least \(A\), including the one at zero,
has integral coefficients as well. At zero the value is one.

To bound the degree, write \(U_i=\max_{j\ge i}m_j,\ U_A=0\).
The sum of the weights \(l2^{-l}\) is at most two, so
\[
 U_i\le(1-1/(2D_i))^{-1}(U_{i+1}+p_i/(2D_i)+1).
\]
The product of the inverse factors is below two, since the sum
of \(1/(2D_i)\) is below \(1/2\). Thus \(U_0\le 2A+\sum p_i/D_i\).
Since \(\sum D_i=2L-2\), (1) puts the degree within the promise.
Compare with the zero polynomial. Adaptivity is handled by forming
the witness after reading the all-zero transcript. \(\square\)

## 5. Exact degree threshold, including uneven precision inside each shell

The preceding certificate has a converse after discretization. Here
the desired output is modulo \(2^p\), with \(p\ge1\). Give each disc
\(t+2Lz\) its own nonnegative precision \(P_t\), for grid representatives
of valuation \(i<A\). A zero means that only integrality is known.
The input is an unknown polynomial over the two-local rationals'
fraction field, with local integrality as in Section 4. The proof
also works coordinatewise for the unramified and nilpotent coefficients
of the source. We assume a uniform degree bound \(d\).

For each level \(i\), build a complete binary tree with the \(D_i\)
discs as leaves. The root fixes the low \(i+1\) bits. Each split
fixes one more low bit. Process levels from \(A-1\) down to zero.
Given the numbers \(n_j\) already obtained for \(j>i\), put
\[
        b_t=P_t-(p-1)+\sum_{j>i}(j-i)n_j .
\]
On this tree define \(g_v(x)\) at integer offsets \(x\). At a
leaf \(t\) set \(g_t(x)=\max(0,b_t-x)\). At an internal node
with children \(u,w\), put
\[
       g_v(x)=\min\{m\ge0:m\ge g_u(x+m)+g_w(x+m)\}.             \tag{3}
\]
Let \(n_i=g_{\rm root}(0)\), and \(N_*=\sum_i n_i\).

**Theorem 3 (sharp full-disc recovery).** The oracle determines the
answer for every polynomial of degree at most \(d\) if and only if
\(d<N_*\). There is a deterministic reconstruction in polynomial
time in the grid size, degree and precision bounds. If the test
fails, a pair of indistinguishable polynomials is explicitly available.
The result concerns the local-integrality promise, not a promise that
the polynomial comes from a Boolean formula.

**Proof of the tree rule.** For a multiset of points at leaves,
the load of a leaf is the sum of subtree point counts along its
path, including the leaf and the root. Call this its potential.
At offset \(x\), the smallest number of points giving potential
at least \(b_t-x\) at every leaf is exactly (3). The root contributes
the total point count to both children. Allocate the two required
counts and put any surplus anywhere. This proves the claim inductively.

There is a dual multiset of the same size, possibly placed differently.
At each of its points, the potential contributed by **all the other
points** on that leaf's path is strictly below \(b_t-x\). At a leaf
this follows by subtracting one, or is vacuous. For \(m=g_v(x)>0\),
minimality gives
\[
             m\le g_u(x+m-1)+g_w(x+m-1).
\]
Take the two child dual multisets at offset \(x+m-1\), then discard
arbitrary points down to \(m\) points. This only decreases child
potentials, and the other points contribute exactly \(m-1\) at
the root. This proves the dual assertion.

**Indistinguishability.** For the first multiset take one factor
\(1-T/t\) per point, using its grid representative and repetitions.
Multiply by \(2^{p-1}\). On a disc of level \(i\), a point at
the same level contributes exactly the number of common tree nodes
to the content valuation. A point at level \(j>i\) contributes
\(-(j-i)\), and one at a lower level contributes zero. Hence the
product has content valuation at least \(P_t\) on every disc, as
well as integrality on the two unused discs \(0,-L\). Its value at
zero is \(2^{p-1}\), its degree \(N_*\). Compare with zero.

**Reconstruction.** Use the dual multiset at each level. To avoid
repeated evaluation points take a formal variable \(Y\), and at
repetition \(k\) of representative \(t\) use
\(s=t+2L Y^k\), starting at \(k=1\). Give polynomials in \(Y\)
the valuation of their least-divisible coefficient, and extend
it to fractions by subtraction. Products add valuations because
the residue polynomial ring is a domain. Distinct repetitions
in the same disc have difference of valuation exactly \(A+1\).
For different discs the valuation of the difference is unchanged.
The Lagrange weight of \(s\) at zero is
\[
                     \prod_{r\ne s}\frac{-r}{s-r}.
\]
Its valuation is the sum \(\sum_{j>i}(j-i)n_j\) minus the potential
from the other points in its tree. By strict duality this is
greater than \(p-1-P_t\), hence at least \(p-P_t\).
Thus arbitrary lifts of the known residues give an error divisible
by \(2^p\) after weighting. This includes the choice zero on
unqueried discs. With \(N_*>d\), ordinary Lagrange interpolation
is exact over the fraction field. No root of unity or field-size
hypothesis is needed.

For explicit arithmetic clear the common polynomial denominator,
then remove its content power of two from numerator and denominator.
The numerator is divisible by that power since the true value is
integral and the interpolation error has nonnegative valuation.
Select any odd coefficient in the new denominator. The corresponding
numerator coefficient divided by it gives the constant answer modulo
\(2^p\), since the exact result is independent of \(Y\).
For the size bound, all \(g_v\) are nonincreasing in \(x\) and
the root count is at most the largest positive demand. Thus
\(n_i\le P_{\max}+\sum_{j>i}(j-i)n_j\), implying
\(n_i\le P_{\max}4^{A-i}\) by summing \(\sum_{l\ge1}l/4^l<1/2\).
All offsets needed for (3) are nonnegative. Stop as soon as they
reach the largest demand or tabulate smaller offsets. Polynomial
degrees and coefficient bit lengths after clearing the denominators
are polynomial in the stated input parameters by the product rule.
The zero-point case \(N_*=0\) uses only the indistinguishability
argument. \(\square\)

For constant precision \(P_i\) on a level the rule simplifies to
\[
 n_i=\min\left\{n\ge0:\ \sum_{l=0}^{A-i}\left\lfloor n/2^l\right\rfloor
           \ge P_i-p+1+\sum_{j>i}(j-i)n_j\right\}.              \tag{4}
\]
Place the points cyclically on consecutive odd residues after
dividing by \(2^i\). At every depth each class gets floor or
ceiling of its fair share. The potential is at least the displayed
sum, while for each point the other-point potential is at most
the same sum at \(n-1\). These are precisely the primal and dual
properties, so the two proofs establish (4) directly.

### Finite jets and decreasing precision within a disc

**Theorem 3a.** Allow each disc its own nonincreasing sequence
\(P_t(0),P_t(1),\ldots\) of nonnegative precisions for the local
coefficients. This includes a finite initial segment at a common
precision followed by zeros. Keep (3), replacing its leaf rule by
\[
 g_t(x)=\min\{m\ge0:\ x+m\ge P_t(m)-(p-1)
                                     +\sum_{j>i}(j-i)n_j\}.       \tag{4a}
\]
Then the same strict threshold \(d<N_*\) is necessary and sufficient.
It suffices to extend any supplied staircase by zeros beyond \(d\).

For the primal proof put all points at their representatives.
At a leaf with \(m\) points the first \(m\) coefficients vanish
exactly, and the potential bound suffices for every remaining
coefficient by monotonicity. This includes the zero-precision
tail, where integrality still matters. Extra points at any leaf
can only improve these properties. In the dual construction a
leaf used \(m>0\) times has other-point potential strictly below
the demand for coefficient \(m-1\), by minimality. Discarding
points preserves this by the same monotonicity.

Use Hermite interpolation at the representatives of the dual
multiset with multiplicities \(m_t\). For \(m_t>0\) write
\[
 E_t(T)=\prod_{s\ne t}\big((T-s)/(t-s)\big)^{m_s}.
\]
The contribution is \(E_t(0)\) times the local series divided
by \(E_t(t+2Lz)\), truncated at \(m_t\), then evaluated at
\(-t/(2L)\). The reciprocal series is integral and has constant
term one. Errors in all used coefficients have valuation at least
\(P_t(m_t-1)\). Evaluation costs at most
\((m_t-1)(A+1-i)\) bits. This is exactly the contribution to
the other-point potential from repetitions at this leaf. The
remaining potential and the higher-level credits are accounted
for by \(E_t(0)\) as before. The dual strict inequality thus
guarantees \(p\) bits. This proof avoids formal extension variables
and applies to the original finite-jet protocol with rational
weights. Table construction remains polynomial in the maximum
precision and grid size. No allowance is made here for arbitrary
precision increases at later orders.

## 6. Sharp constant for the precision scale and the relay consequence

**Theorem 4.** Fix degree \(M(2L-1)\), and allow every coefficient
of every queried disc, with arbitrary adaptive reconstruction. For
parity, the least possible maximum \(K=\max_{t}P_t/D_{v_2(t)}\)
is
\[
                  (6+o(1))M/A                                  \tag{5}
\]
as \(A\) and \(M/A\) tend to infinity. For output modulo \(2^p\),
the same statement holds for the maximum of the **excess**
\((P_t-p+1)/D_{v_2(t)}\). This measures precision, not bit operations.

By monotonicity it suffices to use \(P_t=p-1+K D_i\) for integral
\(K\ge1\). Rounding \(K\) up and down squeezes the optimum. Write
\(x_h=n_{A-h}/2^h\) for \(1\le h\le A\). Equation (4) implies
\[
 2 x_h=K+\sum_{l=1}^{h-1}l2^{-l}x_{h-l}+\epsilon_h,\qquad
      0\le\epsilon_h\le 2^{-h}(x_h+2h+2).
\]
Indeed the floors lose at most \(h+1\), and minimality bounds
the overshoot by the last increment, at most \(h+1\).
Bounding the earlier values by their running maximum, the same
inverse-product bound as in Theorem 2 gives \(x_h=O((K+1)h)\).
Thus \(\sum_h\epsilon_h=O(K+1)\). The coefficients of the inverse
convolution kernel are
\[
 \frac{1}{2-\sum_{l\ge1}l(z/2)^l}
    =\frac{(1-z/2)^2}{2(1-z)(1-z/4)}.
\]
These coefficients are \(1/6+O(4^{-h})\) at index \(h\), by
partial fractions. Hence \(x_h=Kh/6+O(K+1)\) and
\[
             N_*=\sum_{h=1}^A2^hx_h
                    =2L(KA/6+O(K+1)).
\]
Apply the exact threshold. The indistinguishability direction
can use the common upper envelope of all possible queries, so
adaptivity does not help. For excess close to the minimum it
suffices to consider nonnegative \(K\). \(\square\)

**Corollary 5.** Return to the unequal lengths of Section 2. In
the abstract recovery problem with degree \(M\sum_j(2L_j-1)\),
even replacing the entire Hermite formula by arbitrary full-disc
recovery cannot certify improvement via that mode estimate. Indeed
let \(N=\lfloor MS/(2L)\rfloor\) so that \(N(2L-1)\) fits.
With \(P_i\) now the maximum actually requested on level \(i\)
on the zero transcript, Theorem 2 requires
\[
    N-2A < \sum_i P_i/D_i
       \le \frac{E^2}{ML}\sum_i L_{j(i)}b_i
       \le \frac{E^2 SB}{ML}.
\]
The stage budget can even be allocated after seeing the precision
schedule. For \(L=\max L_j\), \(A=o(M)\), this forces
\(E=\Omega(M/\sqrt B)\). Thus the issue is already present in
the **information required** by the general polynomial promise.
The formula-specific input may have additional identities.

### An asymptotically optimal replacement for the source schedule

Use only levels \(0\le i<u\le A\). Put
\[
   H_u=\sum_{i=0}^{u-1}2^{-i}(u-i)=2u-2+2^{1-u},\qquad
   h=\left\lfloor\frac{M(2-1/L)}{H_u}\right\rfloor+1,\qquad
   q_i=h(u-i)_+ .
\]
Use the same nodes and packet packing as in the source. At an active
level it is enough to request the first \(q_i\) coefficients at
\[
       P_i=p+6hD_i+(A+1-i)(q_i-1).                            \tag{6}
\]
Indeed the jet count is \(LhH_u>M(2L-1)\), and
\(\sum_{l\ge1}l^2/2^l=6\) gives the first loss in the cardinal
formula of Section 3. The second loss is exactly the worst cost
of evaluating at \(-t/(2L)\) in the truncated quotient. The source
uses \(h_{\rm old}=\lceil3M/u\rceil\) and
\(p+8h_{\rm old}D_i+8M(A+1)\). When \(u\to\infty,\ M/u\to\infty\)
and \(A\ge 2u\), the leading additive precision cost in (6)
is uniformly \((6+o(1))MD_i/u\), versus \((24+o(1))MD_i/u\).
The number of requested jet coefficients drops by a factor
approaching three. The full interpolation by evaluations in the
source need not use fewer evaluation points just because the
number of requested coefficients falls.

To prove optimality for these allowed levels in the degree-only
model, impose the full-disc envelope \(P_i=p-1+K D_i\) on them
and zero on the others. In (4) the higher, inactive levels receive
no roots. Relabel the active \(x_h\) by \(h=u-i\) and scale by
the actual \(D_i=2^{A-u+h}\). The floor error divided by \(D_i\)
is \(O((A-u+h+1)2^{-(A-u+h)})=O((h+1)2^{-h})\), uniformly in
\(A-u\ge0\). The proof of Theorem 4 now gives
\(N_*=2L(Ku/6+O(K+1))\). Thus even access to the entire polynomial
on those discs needs the same leading constant six. Formula (6)
achieves it with bounded jets under the stated growth conditions.

At a trivalent subdivided SAT root one can sharpen the degree
parameter further. A trivalent equality on three row forms has
degree two in those forms, since the two cubic terms cancel.
For a network with \(n\) ternary clauses and \(n\) variables of
degree three use \(5n\) in the degree numerator in place of
\(M=6n\), without changing the physical wire count in the mode
estimate. This follows from
\(\prod_i u_i+\prod_i(1-u_i)=1-\sum_i u_i+\sum_{i<j}u_i u_j\)
at each equality. More generally use the sum of multilinear degrees
of all lifted row tensors when known. This is a separate saving
on the degree promise. Neither change alters the square-root power
in the generic estimate.

## 7. What changes on the SAT scalar

In one packet the \(2L-1\) possible differences omit the grid point
\(-L\). Therefore a homogeneous product of \(m\) entries contains
the common factor \((1+T/L)^m\). Dividing by this known factor,
the \(2L-1\) single-entry polynomials form a basis of the space
of degree at most \(2L-2\), by evaluation at the remaining points.
For precision lower bounds one must track the cost of the basis
change, and also the cost of obtaining individual entries from
real contractions. The distinction matters. For example with a
full packet of positive unit clauses and a companion packet of
unrestricted variable rows as in [dense common Cauchy](dense-common-cauchy.md),
the full-degree assignment sum includes every map of rows to columns,
with multiplicity \(2^{L-|\mathrm{image}|}\). Merely selecting
the diagonal part does not give a counterexample on the scalar.

There is a useful exact control in the opposite direction. For a full
positive packet let \(U(T)\) be this assignment sum. Define
\(c_t=\mathcal C'(t)/\mathcal C'(0)\), a two-local unit. At the odd node
\(t=1\), only the last row misses its shift. At order one all other
rows must use the shift. The only unused column is 0. Its coefficient
in the last row is \(2L c_1/L=2c_1\), while a used column
\(1\le y<L\) contributes \(2L c_1/(L-y)\) twice, once per value of
the unused column. Hence
\[
    [z]U(1+2Lz)=2c_1^L\left(1+2L\sum_{d=1}^{L-1}1/d\right)
\]
has valuation exactly one. The constant term vanishes. Taking
\(m\) disjoint copies gives full-jet content valuation precisely
\(m\) at this node with \(2Lm\) physical edges. The same calculation
applies to the complete inventory construction with one copy per
ordered pair of labels, and to any number of repetitions. Thus this
simple family, despite having total degree bound \(mL(2L-1)\)
after the unrestricted rows disappear, is visible already at
precision \(m+1\). A degree-only oracle bound would vastly overcharge
it. In particular the general obstruction cannot be asserted for
these SAT instances by identifying an isolated monomial.

**Proposition 6.** For every grid point \(t\), the entire polynomial
\(U(t+2Lz)\) has content valuation exactly \(|t|\). Its initial
nonzero coefficient has order \(|t|\) and after division by
\(2^{|t|}\) is odd. This applies also to \(t=-L\).

Indeed the \(|t|\) rows missing the shift have every entry
divisible by \(2z\). After dividing these rows by \(2z\), their
constant matrix modulo two has a unique one in each row at the
wrapped shift \(y=x+t\bmod L\). This follows because the derivative
after division is \(Lc_t/(t+x-y)\): the only denominator of
valuation \(A\) on a missed row is \(L\) or \(-L\).
The ordinary rows already have this same cyclic permutation
at constant order modulo two. Thus the leading assignment sum
modulo two is that of a permutation of a full set of unit clauses,
which is one. This proves the content assertion, including the
claim used above at \(t=1\).

### Recovering the cyclically shifted scalar at full precision

There is an exact way to preserve this cyclic shift at every
precision. Set \(t=1\). In every full packet divide the final row
of \(W(1+2Lz)\) by \(2z c_1\), and every other row by \(c_1\).
At \(z=0\) this gives a matrix \(R\) with the first \(L-1\)
rows the ordinary shift and the last row \(L/(L-y)\), indexed
by \(0\le y<L\). Subtract that last row's contributions from
columns 1 through \(L-1\) using the first rows. More generally
at any \(t\), divide every missed row by \(2zc_t\), also
multiplying it by the sign of \(t\) for \(t\ne0\). The constant
matrix is the cyclic shift modulo two. The missed-to-missed
block after ordering columns by the wrapped shift has unit
determinant, hence one can restore the cyclic shift exactly
by a two-local row transformation. This alone does not yield an
algorithm because mixing input wires of nonlinear constraints
can destroy the grouping. For \(t=1\) the needed linear terms
have a particularly simple sparsity pattern.

Here is a useful exact consequence for arbitrary row tensors.
Replace each row linear form by the divided form above before
applying \(\ell_0,\ell_1\), retaining the affine constants 1 and
0. This is a new deformation at the chosen node. At \(z=0\)
the only rows differing from the desired wrapped shift are the
missed rows. With \(t=1\), write \(f\) for the number of full
packets. The desired linear form on each missed row is the
available one minus a known combination of the other \(L-1\)
inputs. Expand this correction once per missed row. In every
term, a corrected row has its factors \(\ell_Y\) replaced by their
slopes and a selected column receives its bit as a unary. The other
rows are unaltered. Even shared columns simply receive a product
of these unaries. This requires at most \(L^f\) scalar evaluations
of this divided network with local tensor modifications. At general
\(t\), one may use the same expansion relative to the divided
forms by adding the difference between the desired and available
forms on each missed row. This needs at most
\((L+1)^{f|t|}\) terms. For \(M=fL\) this overhead alone is
within the target when \(|t|\log(2L)/L=O((\log M)^{-11/20})\).
The resulting scalar still uses the cyclically shifted wiring.
The distinction from the origin is essential.

Here is a full-packet example with \(L=4\), two unit clauses on
distinct variables and two unrestricted variable rows. In order
the four rows are positive, positive, unrestricted, unrestricted.
The Eq2 columns have their occurrences paired as \((0,1),(2,3)\)
**after** a cyclic shift by one. Thus before the shift they are
paired as \((1,2),(3,0)\), each joining a clause to its variable.
The original count is one. The shifted rows see one common bit
and the other bit is free, giving two. The same calculation with
the second clause negative gives original count one and shifted
count zero. The example is at the packet level. With monochromatic
labels one may repeat it in disjoint packets, balancing all symbols
at every coordinate. In particular recovery of the shifted statistic
does not itself give the original contraction.

## 8. Reproduction

    python -B experiments/relay_precision.py

The [integer record](../results/relay_precision.json) includes primal
and dual point lists, per-node budgets, precision schedules and hashes.
The independent decision test works directly on monomial coefficients.
For degree \(d\) write the unknown as \(2^{-h}f\) where \(h=(A+1)d\).
Integrality on the zero disc ensures \(f\) has integral coefficients.
Thus the difference of two inputs with the same replies is specified
by homogeneous modular linear equations on the coefficients of \(f\).
At disc \(t\) and order \(j\) the row at column \(i\ge j\) is
\(\binom ij t^{i-j}(2L)^j\), with modulus \(2^{h+P_t(j)}\).
All other columns are zero. Include the two unused discs with zero
precision. Scale each equation to the largest modulus, also covering
the target modulus \(2^{h+p}\) for the constant coefficient.

The target is forced exactly when its scaled row is in the span of
the constraint rows, as seen by Smith diagonalization over the
finite binary ring. The implementation reduces rows by their leftmost
nonzero entries, also inserting the multiple killing each nonunit pivot
to capture its later-coordinate constraints. This test uses no
valuation-tree formulas to decide membership. Check \(d=N_*-1\)
when nonnegative and \(d=N_*\) in all cases.

* 2,418 full-disc profiles, including exhaustive small profiles and
  4,028 independent membership tests.
* 180 decreasing jet profiles with 355 membership tests, including
  175 nonempty recoverable ranges where we explicitly recover the
  constant from the actual lifted residues of binomial polynomials.
* 140 checks of the uniform formula versus the tree calculation.
  For the common precision multiplier, the tabulated normalized
  value at \(A=256,\ M=2^{32}\) is about 5.966. The asymptotic
  value six follows from the convolution proof, not this finite sample.
* 28 positive packet calculations at all shifts for \(L=2,4,8\).
  Ten schedules use both \(5n\) and \(6n\) for the row degree
  bound and check the cardinal losses. The six small schedules also
  pass the exact finite-jet capacity test. The larger schedules
  compare parameters only, without running a large SAT contraction.
