# Simultaneously breaking up shifted components

This note uses the root SAT tensor network, packet lemma and interpolation
variables of [the source snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
The [common-parameter window argument](dense-common-cauchy.md), Section 6,
is the starting point. All logarithms are base two. The claims below are
mathematical arguments, not Lean declarations.

**Reading guide.** Section 1 improves the range of the previous
window algorithm for arbitrary bounded-degree root wiring **when
the packing may be chosen**. Sections 2–4 concern a new rational
normalization, including a recovery identity and a time bound away
from a short list of dyadic poles. Sections 5–8 give progressively
stronger reductions in the other direction. For the shortest route
to the one-query reduction, read the first three paragraphs of
Section 5 and then Sections 6–8. Section 9 gives the testing scope.

## 1. Choosing the packing, without changing the input network

Let \(M\) count the edges after subdivision. Row vertices have degree
at most three and column vertices have degree two. Remove isolated
vertices as scalar factors. Take
\[
 R=\log M,\quad u=\lfloor\sqrt{R/64}\rfloor,\quad
 r=2^u,\quad a=2u,\quad L=2^a,\quad D_{\rm arr}=r^{2a}\le M^{1/16}.
\]
The same argument works with any labels satisfying the load estimate
below. A slot holds one original edge, including both its row and
column ends. For a nonzero integer shift \(t\) join the row owner of
the edge at \(x\) to the column owner of the edge at \(x+t\) whenever
both are real slots in the same packet. There is no wrapping. This
defines a multigraph \(G_t\) on the original owners. At the node \(t\)
it describes all surviving row-to-column interactions, since the
Cauchy kernel there is \(c_t\) times this partial shift.

**Simultaneous packing theorem.** For all sufficiently large \(M\),
one can choose a legal padded packing such that every nonzero shift
has all components of size at most \(M^{79/100}\) in owners. This
holds for arbitrary input wiring, including repeated incidences.
There is a deterministic polynomial-space construction taking
\(2^{O(\log^2 M)}\) time. Alternatively, independent shuffles up to
a directly checkable success test have expected polynomial cost.

First use the original conditional-expectation labelling with
maximum degree three. The real load of each ordered full-label class
is at most \(M/D_{\rm arr}+\sqrt{6M}\). Pad each class to
\[
 H=L\left\lfloor 3M/(L D_{\rm arr})\right\rfloor.
\]
The common height is larger than the minimal rounding in the source
proof. The three conclusions of the packing lemma are unchanged:
the total is at most \(3M\), all orientation constraints hold by the
same slot construction, and each group has at most \(3M/r\) padded
ports per side. Randomly permute the real edges and distinct dummies
of each class over its slots, independently across classes. Set
\(d=\lceil 3R/5\rceil\). Even after exposing \(2d\) assignments the
conditional fraction of real objects among the unassigned objects of
any class is at most
\[
 \rho=\frac{M/D_{\rm arr}+\sqrt{6M}}{H-2d}\le 7/20
\]
for sufficiently large \(M\), since the ratio tends to \(1/3\).

### A stopped exploration

For one fixed shift, start at any oriented port of an owner (at most
\(2M\) starts). Explore nonbacktracking walks one history at a time.
From a row port use shift \(t\), from a column port use shift \(-t\).
At each step the outgoing original edge is still unplaced in the
history. Expose its position uniformly within its class. If the shifted
slot is outside the packet, stop without a certificate. If it is a
previously exposed position, record a collision certificate and stop.
Otherwise expose the object there. A dummy stops the walk. For a real
arrival, record a collision and stop if **either endpoint** of its
original edge meets any endpoint of an exposed real edge, including
the outgoing edge just placed. On a clean arrival, continue from
each other port of the arrival owner, branching into at most two
walks, or record a length certificate at step \(d\).

The fresh-edge invariant follows by induction. The arrival owner was
incident to no earlier exposed edge, and the arrival edge itself is
excluded on the next step. Its other ports are therefore fresh.
Histories are analysed separately, never conditioning one walk on
revelations made in a different walk. This is essential because the
two ends of a real edge have the same slot.

Conditional on any clean prefix, a new clean arrival has probability
at most \(\rho\). For collision with an old slot there are at most
\(2d\) outgoing positions: the shift is a partial injection with no
fixed point. For collision with an exposed endpoint there are at
most \(4d\) endpoints of degree at most three, hence at most \(12d\)
bad real objects in the target class. Both estimates use denominator
at least \(H-2d\), including when the two classes coincide. The
conditional collision probability is at most \(14d/(H-2d)\).

Let \(Z\) count the two kinds of certificates, summed over starts,
histories and all nonzero shifts in the grid. There are fewer than
\(2L\) shifts. Summing the geometric series gives
\[
 \mathbb E Z\le4ML\left[
 (7/10)^d+\frac{14d}{(H-2d)(1-7/10)}
 \right]=M^{1+(3/5)\log(7/10)+o(1)}+M^{1/16+o(1)}
 =o(M^{3/4}).
\]
For the middle expression the powers denote upper bounds. If a
component has more than \(1+3(2^{d-1}-1)\) owners, every owner in
it starts a simple path of length \(d\), by the maximum degree bound.
Each such owner contributes at least one certificate, possibly a
stopped prefix. Hence the maximum component size is bounded by
\(\max(1+3(2^{d-1}-1), Z)\). Markov's inequality gives success with
probability tending to one, and all graphs can be checked directly.

For deterministic construction, fix one class permutation entry at
a time, minimizing conditional expected \(Z\). Enumerate each stopped
history symbolically by branching over possible outgoing positions
and target objects. Use its ordinary stopping rule *ignoring* the
partial construction when defining collisions. Given the fixed
assignments, an inconsistent history has conditional probability
zero. For a consistent one, with \(n_c\) unfixed positions in class
\(c\) and \(j_c\) additional assignments specified there, the probability
is \(\prod_c 1/(n_c)_{\underline{j_c}}\). All denominators divide
\(\prod_c n_c!\), of polynomial bit length. This sums actual certificate
indicators even when several share a prefix. Branching to depth \(d\)
costs \(M^{O(d)}\) per conditional expectation and depth-first traversal
uses polynomial space. The final \(Z\) is at most its initial mean.

### Consequence for low orders

Expanding an owner into its ports, owner tensor and the surviving row
factors costs only a constant in component size. Unmatched columns
and rows add no link between owners. Thus all shifted components fit
the \(M^{4/5}\) budget, simultaneously. In particular Section 6 of
the preceding note applies with \(f=0\) for every retained node, with
no component hypothesis on the input. All coefficients through
\[
 j_0=\left\lfloor M/(R^{1/20}\log R)\right\rfloor
\]
can be computed in polynomial space within \(2^{O(M/R^{11/20})}\)
time, including a prescribed dense weight profile or the unmarked sum.
The same packing is used for every node, so the polynomial is common.
An externally fixed arbitrary packing need not have this property.

## 2. A rational identity combining the windows

For this section take the unmarked sum. Replace the common polynomial
normalization of each row by \(T\). In each packet put
\[
 K_{xy}(T)=\frac{T}{T-(y-x)},\qquad K_{xx}=1.
\]
The resulting rational contraction \(G(T)\) uses the same affine factors
and tensors. At zero its value is exactly the desired count. At infinity
every packet matrix consists of ones. The change also follows by
homogeneous expansion: if \(F_k(T)\) is the coefficient of a variable
marking every occurrence of a row linear form in the original contraction,
\[
 G(T)=\sum_{k=0}^M
   \left(\frac{T\mathcal C'(0)}{\mathcal C(T)}\right)^k F_k(T).
\]
This sums all homogeneous degrees at once, without dividing any
finite-precision residue by the vanished common numerator.

For a nonzero integer difference \(t\), let \(m_t\) be the number of
real ordered row-column pairs of this difference within packets. Each
row has at most one such column. Put \(w=T-t\). Partial fractions of
\(G(T)/T\) give
\[
 G(0)=G(\infty)-\sum_{t\ne0:m_t>0}
 [w^{m_t-1}]\frac{w^{m_t}G(t+w)}{t+w}.
 \tag{1}
\]
Indeed \(G(T)/T\) is proper, its coefficient of \(1/T\) at infinity
is \(G(\infty)\), and in the partial fraction expansion only simple
poles contribute to that coefficient. At zero its residue is \(G(0)\).
In (1) the excess order is nonnegative after multiplying by \(w^{m_t}\).
This derivation uses no limit or analytic approximation.

The infinity term costs \(2^{O((M/L)\log M)}\) polynomial-space time
for bounded-degree SAT. Guess the number of one bits in each packet.
This fixes every row input, so each original row vertex is summed
separately. Count the column assignments with those totals by extracting
the corresponding monomial from
\(\prod_{\{p,q\}}(1+X_p X_q)\), one factor per Eq2 column including
loops. For polynomial space use tensor-product interpolation over
integer grids of size at most \(L+1\) per packet. A packet exponent
cannot exceed its real column count. Evaluate one point and one product
of interpolation coefficients at a time, with a common denominator
dividing \((L!)^{\#\text{packets}}\). All bit lengths are polynomial.
Isolated factors may be put back afterwards.

### What the residue costs

At a pole write \(w=2^{a+1}z=\alpha z\). Multiply each hit row
factor by \(\alpha z\) including its affine constant. The resulting
polynomial series product is \(B_t(z)=(\alpha z)^{m_t}G(t+\alpha z)\).
Unhit rows have a constant contribution
\(t X_y/(t+x-y)\) from each real column in the packet. These terms
are generally dense. In particular the pole order in (1) is not a
bound on the number of such terms.

At \(i=v_2(t)\) multiply each unhit factor by \(2^{a-i}\).
For \(d=y-x\ne t\) we have \(v_2(t-d)\le a\). The geometric expansion
of \(1/(t-d+\alpha z)\) then has integral ratio, and
\(t+\alpha z\) is coefficientwise divisible by \(2^i\). All scaled
row factors are integral, including hit rows, whose regular terms
have the extra \(\alpha z\). Also \(2^i/(t+\alpha z)\) is integral.
Thus the required summand equals
\[
 2^{-b_t}[z^{m_t-1}]
 2^{(a-i)(M-m_t)}B_t(z)\frac{2^i}{t+\alpha z},
\quad
 b_t=(a+1)(m_t-1)+(a-i)(M-m_t)+i .
 \tag{2}
\]
Use working precision \(p+b_t\) for that integral coefficient.
Store the dyadic summands with denominator \(2^{\max b_t}\), add at
that scale, then divide, using integrality of the complete answer.
This needs only \(p+O(Ma)\) bits. In particular (1) is an alternative
exact recovery formula, not a claim that the coefficient extractions
are free.

## 3. All but a polylogarithmic number of poles

In (2) put \(D=L/2^i\). All nonzero differences satisfy \(i<a\).
For the current pole group vertices by coordinate \(i\), including
coordinates beyond the usual taper cutoff. A hit is always local.
At a crossing tile all denominators have valuation at most \(i\).
For the \(b\)-th Newton coefficient the numerator contributes
at least \(i+(i+1)b+v_2(b!)\) by the product formula with numerator
\((t+\alpha z)2^{(i+1)b}b!\). The denominator costs at most
\((b+1)i\). This leaves at least \(b\) bits even before the row
scale, which supplies at least one additional bit. This is coefficientwise
in \(z\): each inverse of a normalized denominator is an integral
geometric series. It follows that the common budget \(P=p+b_t=O(MR^{1/2})\)
allows the same weight \(b+1\) as previously. Local coefficients
are integral by Section 2.

By the same enumerative coding as in
[joint contraction](joint-contraction.md), the sum at this pole
has a group interface of length
\[
 B\le O(r^2+\sqrt{PM/D})
   =O(r^2+M R^{1/4}/\sqrt D).
\]
The group oracles now extract a requested coefficient of \(z\)
through order \(m_t-1\) in their own products. This can be done
by local series multiplication with polynomial overhead, enumerating
only their \(O(M/r)\) physical bits and at most \(2^{O(L\log M)}\)
choices per packet, one packet at a time. Enumerate the group degrees
and the degree in the scalar \(2^i/(t+\alpha z)\) before applying
the digit reduction. For
\[
 D\ge R^{11/10}
\]
the bound on \(B\) is \(O(M/R^{3/10})\); the incident length per
group is \(O(r+\sqrt{PM/(rD)})\) by padded loads. The second solver
with \(v=\lfloor(\log r)/4096\rfloor\) from the preceding note
therefore yields the desired exponent \(O(M/R^{11/20})\).
In particular at \(D\ge R^{8/5}\) even direct enumeration of
the codes works. All costs include polynomial space and the sum
over the fewer than \(2L\) possible differences.

Only \(O(R^{11/10})\) nonzero candidate poles remain, the ones
divisible by a common power \(H_0=2^j\), where \(j\) is the least
nonnegative integer with \(L/2^j<R^{11/10}\). The count follows
either by the grid or by summing \(D\) over dyadic \(D<R^{11/10}\).
This estimate is a count of locations, not a bound on the cost of
their sum.

## 4. A last-level obstruction and the price of moving the last poles

Multiplying all slot differences in packet \(p\) by \(2^{s_p}\)
preserves both endpoint values in (1). It spreads the local bad
valuation levels. Unfortunately it also changes which entries are
compressible. At a pole of valuation \(i\), a packet with \(s_p+a\le i\)
has reduced kernel at the constant term
\[
 \frac{t}{t-2^{s_p}(y-x)}\equiv
 \begin{cases}1&x=y,\\0&x\ne y\end{cases}\pmod2.
\]
All its real slots give a full-rank identity, since for nonzero
differences the denominator has valuation strictly below \(i\). Even
with no tiling assumptions, any split separating every paired endpoint
has to retain full binary matrix rank on those slots. This statement
concerns the **linear kernel**, not the cost of its final scalar sum.
The same holds for arbitrary nonzero packet scales whenever the
current valuation exceeds the maximum valuation of all nonzero
differences in that packet.

There is a precise dichotomy for the valuation strategy. Let \(I\)
be the maximum valuation among actual nonzero scaled differences.
Call a packet active at the top if it realizes valuation \(I\).
Every other packet has the identity property above at **every** top
pole, including packets with no differences. On each top packet,
the column-slot congruence classes modulo \(2^{I-s_p+1}\) are
singletons on real slots. Otherwise two real slots would give a
difference of still higher valuation. Thus the usual crossing-tile
Newton expansion at this level cannot share a degree across two real
columns of a tile. In the power-of-two scaling case there is a
further alignment problem: using group coordinate \(i-s_p\) may
assign different groups to ports of a single original vertex. The
top-level obstruction holds even if this alignment problem is ignored.

### An exact sum over the residual dyadic cluster

For unscaled packets, write \(H_0=2^j\) as in Section 3. The
combined quantity
\[
 G(0)+\sum_{\substack{t\ne0\\H_0\mid t}}
      \operatorname{Res}_{T=t} G(T)/T
\]
equals the constant coefficient of \(G(T)\) using the following
two expansions in a common annulus. For \(d=0\) use 1. For
\(d\ne0\) with \(H_0\mid d\) use
\(\sum_{n\ge0} d^n T^{-n}\); otherwise use
\(-\sum_{n\ge1}T^n/d^n\).
To verify this choose the two-adic radius with valuation \(j-1/2\).
Both series converge, or one can introduce a symbol \(b^2=2\) and
substitute \(T=b^{2j-1}X\). The coefficients of either tail then
gain at least one power of \(b\) per step. Thus all regroupings are
valid modulo any power of \(b\) after finite truncation. Applying
these expansions to the partial fractions of \(G(T)/T\) shows that
only simple poles inside the circle contribute to the \(T^{-1}\)
coefficient. Equivalently the identity follows by multiplying the
partial fraction equation by the denominators, which are units in
this series ring.

Modulo two only the zeroth terms survive extraction of the constant
coefficient: every nonconstant balanced selection costs at least
two powers of \(b\). The combined quantity modulo two is therefore
the Boolean contraction replacing every packet matrix by the
block-of-ones kernel \({\bf1}_{x\equiv y\pmod{H_0}}\).
It has one binary sum per occupied congruence class, at most
\(3M H_0/L=O(M/R^{11/10})\) such sums. This is a compression for
the **combined** quantity. To recover \(G(0)\) the nonzero interior
residues still have to be separated. In particular, the top-level
identity problem cannot be bypassed just by summing a nested family
of these annuli: to leave only zero inside, take \(j=a\), when
every class is a singleton.

## 5. A single exceptional pole can encode the input

Here the oracle problem is to evaluate the residue in (1) to specified
precision given the packed SAT network. In this section we allow a
different legal packing from Section 1. We first treat ordinary integer
slot spacings exactly as in (1).

Take any bounded-degree subdivided SAT input with \(M\) real ports
as above, and let \(d=L/2\). It can be packed so that all of its
slots lie below \(d\). Indeed start with the balanced label classes
of Section 1 and use common padded height
\(H=2L\lceil\max_\gamma X_\gamma/L\rceil\).
Within each packet type, use half the copies with each convention
for the high bit, keeping all other orientation conventions fixed.
When the last pair is equal, the high bit selects a copy. Thus
exactly half of every class is available in the low half, including
types with repeated symbols. This uses \((2+o(1))M\) padded slots.
Every group satisfies the load bound with slack. Even if a fixed
orientation convention were required, one may instead select an
entire low or high half per packet, alternating over copies. Only
within-packet differences matter here.

Add one fresh variable with a single positive unit clause, putting
the clause at 0 and its unary variable companion at \(d\) in one
new packet with equal symbols in every coordinate. The two column
bits are the same Eq2 bit. The label and padding bounds have room
for these two ports and the new packet. If common padded heights
are desired add a whole stock of \(L\) more slots per label class,
using only the stated two real slots. The original network has no
difference of absolute value \(d\) or larger. Write \(G_*(T)\) for
its rational contraction. Summing the fresh bit gives a factor
\[
 \sum_{X=0,1}X(1+T/(T-d))=1+T/(T-d).
\]
The unary companion cancels, including its putative negative pole.
Consequently the residue of the new contraction divided by \(T\)
at \(d\) is exactly \(G_*(d)\); there is no pole at \(-d\).
Since \(v_2(e)<a-1\) for every nonzero original difference \(e\),
the original matrix at \(d\) reduces to the identity modulo two.
Thus even just this **simple** residue modulo two gives the original
SAT parity. The unmarked sum over all diagrams is essential here.

### Counting with odd probe scales

In the variant where a single packet can use an odd integral scale
on its differences, replace \(d\) in the probe by \(d s\), leaving
the entire old input unchanged. For every odd positive integer \(s\)
the same simple residue now returns \(G_*(d s)\). There is a
polynomial-query reduction to these residues for exact counting,
using at most three times the requested binary precision.

For a variable \(U\), put \(A(U)=G_*(dU)\).
For \(e\ne0\) the series
\[
 \frac{dU}{dU-e}=-\sum_{n\ge1}(d/e)^n U^n
\]
has its \(n\)-th coefficient in \(2^n\mathbb Z_{(2)}\).
The diagonal is one. Finite products, signed affine combinations and
the sum over Boolean assignments preserve this coefficient filtration,
so \(A(U)\) modulo \(2^p\) is represented by a polynomial of degree
less than \(p\) for integral \(U\). Ordinary interpolation at odd
points, however, involves nonunit denominators. Use the following
integer-valued extrapolation instead. For \(g(j)=A(2j+1)\),
\[
 A(0)=\sum_{k\ge0}\binom{-1/2}{k}\Delta^k g(0),
 \qquad \binom{-1/2}{k}=(-1)^k\binom{2k}{k}/4^k.
\]
Applying the finite Newton formula to a single \(U^n\) justifies
this identity degree by degree. The factor \(\Delta^k(2j+1)^n|_{j=0}\)
vanishes for \(n<k\) and is divisible by \(2^k k!\) otherwise:
expand by the binomial theorem and use
\(\Delta^k j^h|_0=k!{h\brace k}\).
As \(v_2\binom{2k}{k}=k-v_2(k!)\), the term contributed by
degree \(n\) after multiplication by the binomial coefficient still
has valuation at least \(n\). This proves convergence and justifies
retaining only \(k<p\).

For clarity, binary inputs given only as residues at the **ordinary
odd integers** do incur a precision loss before finite differences.
Request \(p+2(p-1)\) bits per value; form differences before dividing
by \(4^k\). This suffices to recover \(A(0)\) modulo \(2^p\) using
\(p\) queries at \(s=1,3,\ldots,2p-1\). For \(p=n_{\rm var}+1\)
this gives the exact count. Probe scales have \(O(\log p)\) bits.

One may avoid extra precision in the extension-valued variant:
choose \(p\) units in the source unramified extension with distinct
nonzero residues and use Lagrange interpolation on the degree-\(<p\)
representative. Its denominators are units. This variant requires
the residue oracle to support extension-valued packet scales.

## 6. Exact counting at one fixed, unscaled pole

We can remove the scale freedom altogether by allowing higher pole
orders. The following reduction uses the ordinary unmarked kernel in
Section 2. All residue queries are at exactly \(d=L/2\), with the
same \(L\) and the same old packing. We count the order of the pole
of the rational function before summing, so coefficients that happen
to cancel need no special treatment.

**Fixed-pole reduction.** Suppose the residue of \(G(T)/T\) at \(d\)
can be computed modulo \(2^p\) for legal packed subdivided SAT
networks of linear size, whenever the residue is two-adically integral.
Then a count at \(p=n_{\rm var}+1=O(M)\) reduces to \(p\) such
queries. Besides those queries the time is \(2^{O(L)}M^{O(1)}\)
plus polynomial-time packing, and space is polynomial. The residue
inputs use at most \(M+2p\) real edges. Padding stays within the
three conclusions of the source packing lemma. In particular a
uniform \(11/20\) algorithm for this remaining pole on legal supplied
packings would suffice for the original bounded-density problem.

Take the old low-half packing of Section 5. Set \(z=T/d-1\) and
\(B(z)=G_*(d(1+z))\). Write \(B(z)=\sum_{j\ge0}b_j z^j\).
The filtration just proved, or the direct expansion of each old
off-diagonal coefficient with ratio \(-d/(d-e)\), gives
\(b_j\in 2^j\mathbb Z_{(2)}\). In particular
\[
 G_*(0)\equiv\sum_{j=0}^{p-1}(-1)^j b_j\pmod{2^p}.
 \tag{3}
\]
We construct a probe of each order \(1\le k\le p\) with contraction
\(P_k(T)\) such that
\[
 U_k(z)=\frac{z^k P_k(d(1+z))}{1+z}\in\mathbb Z_{(2)}[[z]],
 \qquad U_k(0)=1 .
 \tag{4}
\]
Since \(dT/T=dz/(1+z)\), the queried residue is exactly
\[
 R_k=[z^{k-1}]B(z)U_k(z)
    = b_{k-1}+\sum_{j=0}^{k-2}b_j [z^{k-1-j}]U_k.
 \tag{5}
\]
This is unit triangular at the original precision. The kernels
\(U_k\) can vary with \(k\). No factorial is divided out, and the
unwanted pole at \(-d\) is eliminated in the construction.

### Filling probes densely

A basic unit is two packets with opposite orientation in the high
bit, and the same orientation in every other bit. In each packet
fill a common set \(S\subseteq[0,d)\) and its translate \(S+d\).
Every lower row is a positive unit clause; every upper row is a
unary variable row. Pair each upper slot with the corresponding
lower slot of the opposite packet by an Eq2 column. Those two
column labels agree in **all** coordinates, since the high bit
and its orientation both flip. All variables are fresh, occur once
and have distinct unit clauses. The number of probes is \(2|S|\)
and their real edge cost is \(4|S|\). For one leftover probe use
the single two-slot packet of Section 5.

The unary rows disappear exactly before taking residues. In every
remaining row \(x<d\), the unique column \(x+d\) contributes
\((1+z)X_{x+d}/z\). All other differences \(e\) are either zero
or satisfy \(v_2(e)<a-1\), since a lower row cannot see difference
\(-d\). Those entries are regular integral series in \(z\). After
multiplication by \(z\), a row's constant term is precisely the
bit at its upper slot. The \(k\) upper slots see the \(k\) distinct
Eq2 bits exactly once. Their product sums to one. This proves (4)
and integrality of the queried residues. To compute \(U_k\) through
degree \(k-1\) sum the bits of each packet pair separately, using
at most \(2^L\) assignments, and multiply truncated univariate
polynomials. Use the additional factor \(1/(1+z)\) once globally.

### Complete labels and capacity

For a round take one full basic unit for each ordered pair of labels.
At each slot the orientation map permutes these ordered pairs.
The round has \(L D_{\rm arr}\) probes, \(2L D_{\rm arr}\) real
ports and increases every class by \(2L\). Use whole rounds,
then as many full packet pairs as needed in one last round, then
one partial pair for an even remainder and the optional singleton.
The last round contributes at most \(2L\) real ports per class.
It can be completed by dummy positions. For the singleton reserve
another full stock with common height \(L\). Thus the total padded
mass is at most
\[
 (2+o(1))M+2k+O(L D_{\rm arr})<3(M+2k).
\]
Every group has at most the total padded mass divided by \(r\) on
each side. Orientations may be chosen separately in each packet.
All the packing inequalities still hold for the enlarged input with
the original parameters. If a collision-potential certificate is
desired, choose the old labelling using its actual mean bound: on
this simple subdivided incidence graph, at most \(M(1+2+1)=4M\)
ordered edge pairs have a common endpoint. The expected sum of
squared deviations is at most \(4M\). Uniform rounds leave the
deviation vector unchanged and the last round changes its norm by
at most \((2L+2)\sqrt{D_{\rm arr}}=o(\sqrt M)\). The final potential
is below \(6(M+2k)\) for large \(M\).

The reduction concerns the alternative rational recovery and the
supplied packing. It is not a time lower bound for residues and
does not force a solver that chooses its own packing to use these
examples.

## 7. One unscaled residue suffices

In fact the triangular reduction can be compressed to a single
query with \(k\) the least even integer at least \(5p\). The
underlying reason is cancellation between the two opposite lower
rows of each dense pair. It gives a coefficient bound uniform in
the number of rows in a packet.

**Probe lemma.** Write \(Q_k(z)=z^k P_k(d(1+z))=\sum q_\ell z^\ell\)
for the even construction of Section 6. Then
\[
 v_2(q_\ell)\ge\lceil\ell/5\rceil,\qquad Q_k(-1)=(-1)^k.
 \tag{6}
\]
For each opposed pair of lower rows, denote the two distinct bits by
\(X,Y\). Retaining just their own diagonal and opposite high column
in each row gives the scaled factors
\[
 X+z(X+Y),\qquad Y+z(X+Y).
\]
The labels of \(X,Y\) can be exchanged to put them in this order.
Their product summed over both bits is \(1+6z+6z^2\).
Every other term of either scaled row has the form
\[
 z\frac{d(1+z)}{d(1+z)-e}\,X'
\]
for a bit from another pair and \(0\ne e\ne\pm d\) of valuation
less than \(a-1\). Its degree-\(n\) coefficient for \(n\ge1\)
has valuation at least \(\max(1,n-1)\ge n/2\). Indeed
\(d/(d-e)\) is even and the geometric ratio is its negative.

Expand by choosing \(h\) such other terms with total degree \(n\).
Their coefficient product has valuation \(v\ge\max(h,n/2)\).
Mark every source and target pair of these terms. At most \(2h\)
pairs are marked. At most \(4h-h=3h\) remaining ordinary factors
are in marked pairs, of total degree at most \(3h\). Summing the
marked bits costs no powers of two, since it takes integer sums of
products. All unmarked pairs independently give \(1+6z+6z^2\),
so their degree-\(b\) coefficient has valuation at least \(b/2\).
Thus the total degree is at most \(n+3h+b\le5v+b\) and the
valuation at least \(v+b/2\). The bound survives addition. Substitution
at \(-1\) converges and gives the second assertion of (6) because the
unscaled probe has count one at the original point.

**Single-pole theorem.** Put \(C(z)=B(z)Q_k(z)\). By (6) and
\(v_2(b_j)\ge j\), all coefficients of \(C\) of degree at least
\(k\ge5p\) vanish modulo \(2^p\). The single query returns
\[
 \begin{aligned}
 R_k&=[z^{k-1}]C(z)/(1+z)\\
    &=(-1)^{k-1}\sum_{j<k}(-1)^j[z^j]C(z)\\
    &\equiv (-1)^{k-1}C(-1)=-G_*(0)\pmod{2^p}.
 \end{aligned}
\]
This is a many-one reduction up to negation of the answer, with no
interpolation or enumeration of probe assignments required by the
reduction. It takes polynomial time and adds at most \(10p+2\)
real edges. For \(n_{\rm var}\) occurring variables take
\(p=n_{\rm var}+1\); unused variables can be handled afterwards.
Equation (1) also shows that all contributions other than this pole
cancel modulo \(2^p\) on the augmented instance, counting the infinity
term with its prescribed sign. The claim is a reduction for the new
rational kernel at a supplied packing. The original Hermite kernel
itself has no such poles.

## 8. Combining the two constructions on the same packing

We can improve the order to \(2p\) by using half-filled probes. For
simultaneous small shifted components we use a further linear padding
allowance, stated explicitly below. These constructions still use
unscaled differences.

**Sharper probe lemma.** Restrict each basic pair to
\(S\subseteq [0,d/2)\), along with \(S+d\). Then
\[
                    v_2(q_\ell)\ge\lceil\ell/2\rceil.
 \tag{7}
\]
In Section 7 every off-pair difference is now a nonzero \(\delta\)
or \(d+\delta\) with \(|\delta|<d/2\). Hence \(d/(d-e)\) has
valuation at least two. An off-pair term of degree \(n_i\ge1\)
costs at least \(\max(2,2(n_i-1))\ge n_i\). For a choice of \(h\)
such terms, let \(v\) be their total valuation, \(n\) their total
degree. Thus \(n\le v,\ 2h\le v\).

Make a directed edge from the row pair making each choice to the pair
whose bit it uses. Say \(s\) touched pairs have no incoming edge.
At most \(h+s\) pairs are touched, and \(s\le h\). Each of the \(s\)
pairs has one or two selected rows. Its bits occur nowhere else:
if one ordinary row remains, the sum over its bits gives \(2+4z\),
and if none remains the sum gives 4. Thus the valuation gains at
least \(s\), even coefficientwise. The total ordinary degree available
in touched pairs is at most \(2(h+s)-h=h+2s\).
For untouched degree \(b\), the overall degree is at most
\[
 n+h+2s+b\le 2(v+s+b/2).
\]
This proves (7). The single-residue proof now works for any even
\(k\ge2p\), including \(k=2p\), with \(4p\) added real ports.
A complete round uses \(L D_{\rm arr}/2\) probes. Pad uniformly by
including also the complementary translated slots in the **inventory**
as dummies. Thus the padded cost is \(4k+O(LD_{\rm arr})\). Real
loads are uniform across a whole round since each physical slot
that is used runs through a bijective image of all label pairs.
Combined with the low-half old packing of Section 5 the total fits
\(3(M+2k)\).

### Requiring all the small components as well

Take \(k\) to be the least even integer at least
\(\max(2p,M)\). Allow \(4M+o(M)\) padded slots for the old part,
using a common height rounded up to a multiple of \(2L\). Keep
all its real edges in the low half as in Section 5, and shuffle
only among the available low-half slots of each label class.
Their effective height is \((2+o(1))M/D_{\rm arr}\). The combined
padding is
\[
 4M+4k+o(M) < 3(M+2k).
\]
Class orientations, collision and group bounds are as before.

The stopped exploration of Section 1 applies to the available slots;
attempts to enter a forbidden position simply end a walk. Use depth
\(d'=\lceil R\rceil\) (distinct from the pole \(d\)) and occupancy
bound \(0.51\) for large \(M\). Column owners have degree two, so
over two steps there are at most **two**, not four, continuing
branches. At depth \(j\) the expected number of clean prefixes
per start is at most \(2(\sqrt2\cdot0.51)^j\).
The collision term still sums to \(O(L D_{\rm arr} R)\).
Thus the expected number of certificates over all shifts is at most
\[
 O(ML(\sqrt2\cdot0.51)^{d'}+L D_{\rm arr}R)=o(M^{3/4}).
\]
The radius-\(d'\) ball bound is now \(O(2^{d'/2})\).
The same conditional expectation construction works. Every probe
pair is disjoint in the physical wiring from every other pair and
from the old part, so its shifted components have \(O(L)\) owners.
The resulting packing therefore has simultaneously small components
and the single-pole recovery property. The deterministic time for
choosing this additional property is \(2^{O(\log^2 M)}\), or expected
polynomial time with the verification test. The version without this
property uses only deterministic polynomial-time packing.

This distinguishes two questions. Avoiding large shifted components
is possible on every input. It does not by itself make high orders of
the rational deformation inexpensive, even on the same packing.

## 9. Reproduction and scope

Run from the research root. Only the third check requires SymPy.

    python -B experiments/shift_packing.py
    python -B experiments/shift_residues.py
    python -B experiments/fixed_pole_count.py
    python -B experiments/one_pole.py

Each command writes its own JSON record with source hashes in results.

* The first test checks the stopped-history conditional expectation
  against all 40,320 permutations of eight objects. On that toy instance
  it obtains a descent from \(596/105\) to zero. For two regular
  subdivided SAT roots, real edge counts 49,152 and 196,608, the
  maximum component sizes over all nonzero shifts were 20,196 and
  81,331 under sequential placement, then 15 and 20 after seeded
  shuffling at the same heights. These are finite comparisons with
  \(r=2\), not runs at the asymptotic parameters or a timing bound.
* The second test uses six signed instances with real and empty slots.
  Each residue is obtained both by ordinary rational series and by
  scaled modular arithmetic using (2). All 60 locations were checked,
  with the count reconstructed modulo \(2^9\).
* The third test uses three signed triangles and pole orders 1–4.
  It clears denominators before calculating the derivatives by the
  product rule at \(T=d\), and compares with triangular recovery in
  \(z\). Complete full-round orientations are tested independently.
* The last test computes scaled series without discarding any term
  below the requested residue order. It uses five sign patterns,
  precisions 4, 5, 8, 12 and both the \(5p\)-rounded and \(2p\)
  constructions. It checks the coefficient bounds on the computed
  range, the residue and the original truth table. The triangle
  tests use small algebraic fixtures. The asymptotic packing and
  all-order estimates rely on the proofs, not extrapolation from these
  fixtures. The optional odd-scale variant is not used by the final
  reduction or tested here.

The original Hermite recovery still requires orders of size
\(\Theta(M)\) at odd nodes. Section 1 alone supplies a sublinear
window. The alternative rational algorithm still needs the interior
residues of Section 3. An arbitrary legal supplied packing for that
last task already admits the reduction in Section 8. The open
algorithmic issue is how to exploit further freedom in the layout,
or a different joint identity, to avoid paying for that contribution
as an arbitrary high-order residue.
