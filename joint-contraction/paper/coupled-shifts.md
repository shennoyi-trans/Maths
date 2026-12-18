# Joint discrepancy sums, shift-dependent contraction and the cost of small groups

We use the [common Cauchy parameter](dense-common-cauchy.md) and
the discrepancy interface of [pair Gauss, Section 12](pair-gauss.md).
This is a mathematical note with finite checks, outside the Lean paper.
Logarithms are binary. We use the source's polynomial deformation
and its [root notation](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
Sections 1 and 2 contrast full support of a discrepancy table with
a fast scalar calculation on that same example. Sections 3 and
4 give a different, fully occupied cubic family and contrast two
groupings of the very same packing. Section 5 studies typical
cubic graphs, with layout and groups chosen after seeing the input.

## 1. A joint test at a growing scale

**Theorem 1.** There are legal padded root instances with complete
uniform ordered label inventory, growing packet length, and a single
required Taylor coefficient at an odd node with the following properties. Put
\(R=\log M,\ u=\Theta(\sqrt R),\ r=2^u,\ N=M/\sqrt u\).

* A uniform profile on all unordered distinct group pairs has
  weight \(\Theta(q_e L^2/u)\) on pair \(e\) with \(q_e\) parity
  tiles. It has \(2^{\Omega(N)}\) contributing Newton words.
* Give each end of a mode code a private copy. Sum over all pairs
  of copies whose coordinatewise XOR is \(d\), including the physical
  column sums and **all** signs at this coefficient. For the full
  standard profile codes with the zero extension specified below,
  every common permutation of the codewords
  has at least \(2^{\Omega(N)}\) different nonzero discrepancy
  sums modulo the working precision. This holds also at the smaller
  precision in [relay packing, (6)](relay-packing.md) with the
  degree adjusted as described below.
* In a natural exact encoding of the same coefficient by active
  lists, every string in a cube of dimension \(\Theta(N)\) survives,
  under any common recoding into the minimum number of bits.
  The same holds for the active subset of the profile in which
  each tile has the specified weight and count below. On that
  cube a pointwise polynomial selector needs full degree.
* The active packets are joined by shared bits with nonsingular
  pair interactions, and by binary positive clauses. They can
  have a linear fraction of those
  interactions crossing every partition into small packet clusters.
  All these claims use one packing for the entire node. At that
  node there is a separate algorithm for the **scalar**, described
  below, that never constructs the discrepancy table.

Here a mode word is an exponent vector. The standard profile codes
allow every vector of the given cheap weight, with no test of
whether it can be realized by the target rows. The active encoding
removes identically absent modes and enforces the degree bound
before introducing discrepancies. These two choices give different
auxiliary tables. Only their zero entries have to agree.

### Slots and owners

For integers \(u\ge16\) take \(a=2u,\ L=2^a\) and
\[
 h=4\left\lfloor L/(128\sqrt u)\right\rfloor,\quad n=2h,\quad
 t=n+1,\quad J=2\left\lceil
  \frac{2^{64u^2}}{4(L+n)r^{2a}}\right\rceil,\quad
 B=Jr^{2a},\quad M=2(L+n)B .
\]
Use the four-packet inventory of [dense common Cauchy, Section 3](dense-common-cauchy.md).
For each ordered pair of full labels and copy number in \([J]\)
use two short packets of real length \(n\) and two full packets,
all padded to \(L\). At slot \(j\) exchange the two words in
coordinates indexed by the set bits of \(j\). Call the resulting
ordered pair the row and column labels of this slot. For each
slot this exchange permutes the entire inventory. Thus every
real label pair occurs \(2(L+n)J\) times, the collision potential
is zero, padded mass \(4LB<2M\), load per symbol \(M/r\) on
each shore. As in that construction we allow the larger common
padding height, within the three source packing bounds. The
rounding to even \(J\) does not affect \(R=64u^2+o(1)\).

Use short positive clauses, short unary unrestricted variable
rows, full negative unit clauses and full variable rows. In
the short clause packets pair copies at each of the first
\(h\) slots, separately per ordered full pair, and use one
positive binary clause on each pair. At the other \(h\)
slots use positive unit clauses. Let
\(m_0=n\) for a normalized kernel and
\(m_0=\lfloor n/\lceil\log_2 u\rceil\rfloor\) for the unmodified
kernel. At full variable slots \(x<m_0\) pair the \(J\) copies by an arbitrary
perfect matching separately for each \(x\) and ordered pair of
words. Use one degree-two equality variable per pair of rows.
All other full variable rows are unary unrestricted. Row labels
are constant on every owner.

Start with one Eq2 column per corresponding pair of clause and
variable slots. For each \(j<n\), swap the mates of the short
clause slot \(j\) and the full clause slot \(y=t+j\) of the
bundle whose initial labels are exchanged by \(j\mathbin{\rm xor} y\).
This keeps both full labels of the slots equal at the two matched
addresses and gives a bijection. The matched full variable slots
are at \(y\), not at \(x=j\). We can additionally permute the \(J\)
copies in that match. The original formula has no repeated variable
in a clause. It has \(Bh/2\) disjoint binary clauses on singleton
variables and otherwise only unit constraints,
with each equality variable serving two negative clauses at \(x<n\).
At the original point its count is \(3^{Bh/2}\). The nontrivial
joint computation below is in the deformed scalar.

### Why the two ends must still be summed together

Take \(T=t+2Lz\) and \(c=\mathcal C'(t)/\mathcal C'(0)\).
This is an odd two-local unit and
\[
           c=-\prod_{j=1}^t (L+j)/(L-j)
\]
since \(t\) is odd. Every real short positive row misses the
shift. For the normalized version multiply **every** row entry
of the original kernel by the single affine polynomial
\[
         g(T)=1+\frac{-1/c-1}{t}T .
\]
It has two-local coefficients because \(t\) is odd and \(c\)
is a unit. At zero it preserves the input identity. On all
source discs it is integral, and it preserves every crossing
divisibility and local zero. The scalar degree is now at most
\(2LM\). The original taper gives \(3ML\) or more samples
counted with multiplicity, and its recovery proof only requires
strictly more than the degree. In the smaller schedule take
\(\lfloor 2M/H_u\rfloor+1\) as the step in place of
\(\lfloor M(2-1/L)/H_u\rfloor+1\). Neither changes the leading
precision. Put \(C=-1\) in this version and \(C=c\) in the original.
At order \(d_*=(3h/2)B\) each short clause takes its linear term
and every other factor takes the constant term. Indeed, a binary
clause on two row arguments \(p,q\) has weight \(p+q-pq\).
It forces at least one order, and its initial term takes
**exactly one** of the two rows. Both rows use the same
deformation variable. This order is
below both requested jet lengths. The short kernel there is
\(2LC/(t+x-y)\) on the real prefix. Full variable equalities
now see the two bits of short packets on their shifted columns,
with arguments \(CX,CY\). Their joint factor is
\[
 E_C(X,Y)=(1-CX)(1-CY)+C^2XY,\quad
 E_C=\begin{pmatrix}1&1-C\\1-C&1-2C+2C^2\end{pmatrix}.
                                                               \tag{1}
\]
All entries are positive, and \(\det E_C=C^2\) is a unit.
This preserves a genuine link even modulo two. The full negative
packets have independent bits, since every full variable row
other than the displayed equality rows sums to one and the
equality rows see only short bits. Each full negative packet
thus contributes \(2^t(2-C)^{L-t}\). In particular no extra
free bit is to be charged for a short column.

After the exchanges the matchings on the \(J\) short copies
can be prescribed separately for each slot of each initial
label pair: at fixed \(j\) the map to full bundles is a
permutation. For instance divide copies into equal halves
and choose an independent bijection from left to right at
each slot. One may fix the first two bijections to give
one alternating cycle, ensuring connectivity within each such
bundle family. At every other slot the connections are free.
For sufficiently large \(u\) there exist choices for which
every partition into clusters of at most \(M^{4/5}\) copies
cuts at least a third of these \(m_0J/2\) edges. Indeed, for
subsets of the two shores of total size \(s\le M^{4/5}\)
with sizes \(x,y\), the chance of at least \((m_0-2)s/4\)
internal random edges is at most
\[
  2^{(m_0-2)x}(2y/J)^{\lceil(m_0-2)s/4\rceil}.
\]
Expose the positions of the hits in each permutation without
replacement. Since \(J\ge M^{9/10}\) eventually, summing over
at most \(M^{2s}\) choices at each \(s\ge1\) gives less than
one. Use the same successful pattern for every family. Sum the
internal bounds over parts and add the two fixed matchings.
There are \(\Theta(N)\) equality links for the normalized kernel
and \(\Theta(N/\log u)\) for the original one. In **both**
versions one can use the same construction independently on
the \(h\) slots paired by the binary clauses, giving
\(\Theta(N)\) active links with the stated expansion. At
leading order the binary interaction on a pair of distinct
packets is \(p(X)+q(Y)\), where the letters now denote scaled
linear forms. Restrict both words to zero and all-one. The
resulting determinant is \(-p(\mathbf1)q(\mathbf1)\ne0\).
Choosing the first two matchings in each list to be cycles
makes the clause circuit and equality circuit visit all the
same packet copies.

### Counting the surviving discrepancies

On every short tile of a bichromatic packet use degrees
\(0,\ldots,h-1\). Set \(H=\mathrm{lcm}(1,\ldots,4h)\).
Remove \(2LC/H\) once per short clause. The resulting local
entries \(H/(t+x-y)\) are positive integers, and so are the
crossing differences
\[
       \frac{H\,2^b b!}{\prod_{j=0}^{b}(t+x-y_0-2j)} .
\]
This follows by differencing on the real prefix of parity
\(y_0\). Degrees at least \(h\) have zero moments on that
prefix. At either end of the private code, one direction is
a coefficient of the row product and the other a product of
outgoing moments. At the all-one column assignment the two
private values need not coincide for their product to be
strictly positive. It suffices that both words have at most
\(h/2\) mode occurrences per tile and only those degrees.
Every such pair contributes, as the coefficient requests
can all be assigned to distinct unit rows (there are exactly
\(h/2\) on each parity), with local factors on the remaining
clauses. Other assignments give nonnegative terms.

Every coefficient on a short positive row is divisible by
\(z\), including for degrees beyond the real prefix: the
full tile has parity opposite to the shifted slot. Endpoint
differences for degrees \(b\ge h\) use columns outside the
real prefix and need not have the sign above. Consequently
we specify an exact preprocessing convention: drop degrees
with identically zero source **at both ends** before splitting
copies, or assign zero at both ends of the original code for
such lists. This leaves all ordinary counts unchanged. Also
drop words exceeding the available target degrees at both
ends. Variables on unary unrestricted rows disappear exactly.
Full negative and equality rows cannot read a nonconstant
crossing mode at the chosen order. For the standard codes
we further zero both copies on any word that requests such
a crossing at either end. These tests use the packet inventory
and are decidable at either endpoint, before looking at \(d\).
The claimed standard-code result uses these zero extensions.
For a compact encoding that also handles the whole profile,
retain lists with at most \(h\) occurrences per tile on the
real degrees. Some requests may then compete for a binary
clause. To use the full-cube conclusion for this encoding we
need feasibility, as detailed below.

Use \(B_1=(1-1/r)B\) bichromatic short clause packets,
\(b_e=2Jr^{2a-2}\) per unordered distinct first-symbol pair.
Prescribe on each tile \(h/2\) occurrences with weight
\(w_0=(h/2)^2+h/4\). Select one degree from each pair
\((2j,2j+1)\) for \(0\le j<h/2\), choosing the larger
degree \(h/4\) times. These choices meet the prescription.
Thus at the uniform profile \(w_e=2b_e w_0\), with \(q_e=8b_e\),
the global set \(S\) of codes obtained by these choices has
\[
                 |S|\ge \binom{h/2}{h/4}^{2B_1}=2^{\Omega(N)}.
\]
Its total weight is \(O(Bh^2)<P\). Its total code length is
\(O(N)\) by the partition bound of [joint contraction](joint-contraction.md).
No short list need be materialized; feasible lists of given
weight with per-tile degree and count conditions can be counted
and unranked by the ordinary suffix recurrence including the
remaining count. For arbitrary standard codes, fix \(s_0\in S\).
Every \(s_0\oplus s\) for \(s\in S\) has a positive term
when \(S\) is the displayed family with \(h/2\) requests.
For the active codes take exactly the lists admitting a
placement into distinct clauses. The placement is a bipartite
matching of requested occurrences to available clauses, with
all clauses in any conflict belonging to the same unordered
group pair and even the same direction. Thus two individually
feasible words, used at opposite ends, have compatible target
placements. At every group pair the active set now occupies
more than half the minimum binary cube, so every translate
intersects. This is an existence statement for the compact
indexing. It imposes no efficiency assumption on ranking
the feasible lists of the whole profile. For the restricted
per-tile prescription all lists are feasible and the suffix
recurrence above supplies efficient ranking. No part of this
argument assumes independence of the physical bits.

### Simultaneous height bound, including the sum over profiles

Write \(C=-A/D\) with \(A,D>0\) odd in lowest terms. For the original kernel the
unreduced products in the formula for \(c\) are consecutive
products of length \(t\), so they both have the factor \(t!\).
More precisely \(A,D\le\binom{L+t}t\) after reduction.
For large \(u\), \(h\ge L/(64\sqrt u)\), so
\(\log_2\binom{L+t}t\le t\log_2(e(L+t)/t)\le 10h\log_2 u\).
The normalized choice has \(A=D=1\). Thus in either version
clearing \(D^2\) for each of the \(Bm_0/2\) interactions
costs at most \(24Bh^2\) bits in the product, since the largest
cleared entry is at most \(5\max(A,D)^2\).

Here is a deliberately loose bound that works **off the diagonal**.
Each scaled target row coefficient is at most \(nH\,2^h\)
in magnitude, by the forward difference formula as a sum.
The nonnegative terms of a leading clause at fixed input
number at most \(2(h+1)\).
An outgoing moment is at most \(h2^h\). There are at most
\(nB\) outgoing occurrences even for inconsistent words,
because degree caps are imposed on both copies. There are
at most \(2^{nB}\) short physical assignments. A word on a tile
is a weak composition with sum at most \(h\), so even **two**
full words take at most \(8Bh\) bits to enumerate without
their profiles. Each word has a unique profile.
Using \(\log_2 H\le16h\) from the dyadic lcm estimate in
[dense common Cauchy](dense-common-cauchy.md), any nonempty
sum of these positive cleared terms is bounded by
\[
     2^{24Bh^2+nB+8Bh}
        \big(2(h+1)nH\,2^h\cdot h2^h\big)^{nB}.
\]
The common outside factor is
\[
 (2LC/H)^{d_*}\big[2^t(2-C)^{L-t}\big]^B D^{-Bm_0}.
\]
Its valuation is at most \(nB(a+1)+tB\). The total valuation
is thus below \(128Bh^2\) for sufficiently large \(u\).
This is less than \(ML/u\), since \(h\le L/(32\sqrt u)\).
Both working precisions exceed this quantity. In particular
combining profiles without negative multipliers cannot cancel
this leading order. The same argument works with the selected
discrepancies in the uniform profile and zero discrepancy in
all other profiles. In the unmarked sum, all admissible
weights at this order total at most \(2Bh^2\).

Finally, a polynomial multiplier on the full active cube that
preserves the zero entry and kills all others individually
must reduce modulo two to the indicator of zero. Every entry
has valuation strictly below the precision. The unique multilinear
polynomial of that indicator is \(\prod_i(1-d_i)\), which has
full degree. This completes Theorem 1. The argument does not
bound arbitrary signed filters that exploit relations **between**
different discrepancies. \(\square\)

**Corollary 2 (failure after summation).** On the active cube
of dimension \(b\), truncate the usual inclusion-exclusion
polynomial for exact agreement after degree \(j<b\). The
aggregate answer at the required coefficient is wrong modulo
the actual precision. This holds even after adding the exact
contributions of all other profiles. The same holds if the
other profiles use truncation at the same degree with the
specified zero extension.

**Proof.** At a word of positive weight \(s\), the truncated
polynomial is \((-1)^j\binom{s-1}{j}\). Thus all errors have
the same sign after removing the common factor. At least one
is positive in magnitude. The height bound absorbs another
\(b=O(N)=o(Bh^2)\) bits, or the largest profile bit length.
For other profiles one may use their active codes or standard
codes for profiles of total weight below \(P=O(ML/u)\),
whose bit lengths are \(O(N)\). Thus the **sum** of the
errors survives. \(\square\)

## 2. Computing all the orders despite full discrepancy support

The following observation uses *different* boundary data. It
applies at every precision and includes all powers of the
common parameter. In particular the part above the first
nonzero coefficient is not a truncation error.

**Theorem 3 (one endpoint per wire).** Make small clusters of
the physical network. Keep both the affine row and column
operations of each packet local, with an Eq2 wire between
two cluster inputs for each split column. Split original row
owners can be separate small tensors. Absorb internal wires.
Suppose the resulting network has \(O(M)\) Boolean wires and
can be batched into \(O(M^{1/5})\) clusters of size
\(O(M^{4/5})\) in ports and original operations. In each cluster
a local table entry is accessible in \(2^{O(M^{4/5})}\) time
and polynomial space. Self-wires can be summed first.

Set aside \(f\) wires as ordinary bits. Orient every other
wire toward one of its ends. At a cluster \(v\), write the
table as a multilinear polynomial on its incoming bits, with
arbitrary dependence on all the other bits. Suppose the sum of
the respective degree bounds is \(k\). The degree is taken
**after** private summation. One can contract in polynomial
space in time with exponent
\[
 O\left(\frac{M^{8/9}+f+k\log(2+M/k)}{\sqrt R}\right),          \tag{2}
\]
with zero entropy term at zero. This holds for integral ring
entries with polynomial descriptions and digit reductions as
in [joint contraction](joint-contraction.md). For \(k=0\)
the directed wires require no communication.

**Proof.** Say \(I_v,O_v\) are the incoming and outgoing
positions, and \(b\) denotes fixed ordinary bits. For \(S\subseteq I_v\)
and \(T\subseteq O_v\) send their indicators on the corresponding
edges. The new local entry is
\[
 G_v(S,T;b)=
 \sum_{y\in\{0,1\}^{O_v}}\left(\prod_{e\in T} y_e\right)
 \sum_{U\subseteq S}(-1)^{|S|-|U|}F_v(\mathbf1_U,y;b).         \tag{3}
\]
The inner sum is a Boolean coefficient in the incoming
variables. On each directed wire the tail has the physical
bit and multiplies by it if requested, while the head has its
coefficient index. Summing the request reconstructs the
original evaluation. This applies around directed cycles as
well: in the expanded finite product each bit belongs to
one tail, so exchanging the two finite sums proves the
identity without an ordering assumption. For a single wire
the equality is \(F(0)+x(F(1)-F(0))=F(x)\).
Only \(k\) requests in the entire network can occur. In a
cluster touched by multiple circuits, (3) uses the very same
local table across all of them. Substituting separate one-wire
marginals would generally change the result.

Allocate the number of requests per ordered pair of clusters
and encode the subset by its rank in that list. The total
length including rounding and ordinary bits is at most
\(f+O(M^{2/5}+k\log(2+M/k))\) by the product-of-binomials
bound. Invalid ranks give zero. Each entry of (3) requires
only \(2^{O(M^{4/5})}\) operations by streaming the subsets
and assignments. Count allocations use \(O(M^{2/5}\log M)\)
bits. Use a Boolean contraction after digit selection at
scale a sufficiently large constant times
\(M^{8/9}+f+k\log(2+M/k)\), as in
[hidden sum, Proposition 1](hidden-sum.md). The maximum
degree fits the nine-tenths power of this scale. Local and
allocation costs are absorbed by its first term.
\(\square\)

**Corollary 4.** For the instances of Theorem 1 the whole
deformed scalar, at any retained node and working precision,
has time exponent \(O(M\log R/R^{3/4})\) in polynomial space.
This includes all requested Taylor coefficients, a specified
profile or their sum, and the corresponding zero-discrepancy
answer. In fact one can do this even if the full negative
packets are paired to the full variable packets by arbitrary
additional label-compatible permutations. The assertion about
the leading coefficient used the more particular wiring
above. Here the change may also be applied before the swaps.

Indeed put all variables and all clauses in separate batches
of whole packets and orient every shared column from the clause
packet to the variable packet. Keep the at most \(Bm_0\)
ports of nontrivial variable row owners and the \(Bh\) binary
clause ports as ordinary bits.
Every other variable row sums to one, coefficientwise,
including after marking. With fixed ordinary bits, the
variable-side packet is a product of at most \(m_0\) affine
forms in **all** its input columns. Its Boolean degree is
at most \(m_0\), since replacing powers by first powers does
not increase degree. The unrestricted short companion is
constant. Hence \(f+k=O(B(m_0+h))=O(N)\), with no sparsity
required of the individual row forms. A clause packet can
receive arbitrarily many requests. Sum its physical assignment
once with the requested column bits inserted. For unmarked
calculation all signs and modes are added before (3).

There are \(O(M/L)\) packets. Grouping them and row owners
into the batches of Theorem 3 is possible since \(L=M^{o(1)}\).
For a fixed profile, allocate per-packet weight before batching
at cost \(O((M/L)\log M)\) in the exponent. A packet has
only one group pair at the chosen coordinate. Evaluate its
marked row factors on one bit assignment and take the prescribed
weight from their product. The individual input forms remain
linear before multiplication. Allocate Taylor orders per batch
and use ordinary polynomial arithmetic inside. Total degrees
are polynomial, also after the affine normalization. Digit,
allocation and local costs are absorbed in (2). This proves
the exponent using \(N=\Theta(M/R^{1/4})\). \(\square\)

This bypasses a physical cut as well. Choose the original
matching between full negative and full variable copies
independently per slot and ordered label pair as in
[dense common Cauchy, Section 5](dense-common-cauchy.md).
Even after the swaps, \(L-n\) full slots per pair remain
unchanged. At least half their columns must leave clusters
of size \(M^{4/5}\) by the same subset estimate as in
Theorem 1, applied to each parity. Those matchings have no
effect on (1), since the surviving full rows only read short
bits. The network can therefore have a linear number of
physically split Eq2 columns. Simply deleting the constant
variable rows does not delete those bits at a nonconstant
variable packet: every remaining row form has a coefficient
at every column at a generic deformation point.

## 3. What fails for cubic owners, even with arbitrary wire bases

The parameter in (2) is meaningful for full precision only
if the incoming degree is small. The following test exposes
an obstacle *after summing all internal wires of a batch*.

**Theorem 5.** There are legal fully occupied root layouts on
simple cubic clause-variable graphs with all clauses negative,
and a shift \(t=1\), for which every partition into clusters
of at most \(M^{4/5}\) whole packets per cluster satisfies
\[
                         f+27k\ \ge\ M/40 .
\]
Here a packet is one vertex with its row output and column
input legs. Each original ternary owner is a separate vertex,
assigned arbitrarily to clusters, including clusters with no
packet. A column is one Boolean wire joining its packets.
Contract all internal wires of each cluster. Allow independent
invertible two-local changes of basis on each remaining Boolean
wire and arbitrary directions in Theorem 3. The conclusion
holds at every positive precision at \(T=1+2Lz\) for integral
\(z\), even with bases chosen after evaluation. It also holds
for the constant jet. It is about this representation of the
deformed network with individual wire bases.

**Construction.** Take the same \(u,L,r,a\) and use
\(J=\lceil 2^{64u^2}/(18Lr^{2a})\rceil\),
\(M=18LJr^{2a}\). For every initial ordered pair of full
words make 18 pools of \(J\) full packets: a clause pool
and a variable pool for each \((i,j)\in[3]^2\), with
\([3]=\{0,1,2\}\). Use the same orientation exchanges as
above. At each slot \(y\), separately permute every pool
onto \(J\) blocks. In each block match clause port \(ij\)
to variable port \(ij\) by Eq2. For \(y>0\) use that same
block of **packet names** to form the row owners at \(x=y-1\).
For \(y=0\) use \(x=L-1\). On the clause shore group by \(i\)
and make one negative clause per triple; on the variable shore
group by \(j\) and make one equality owner per triple. These
are legal full labels because at any fixed row slot all the
packets of the initial ordered pair have the same labels.

Make one final modification. Number the nine colours \(ij\)
by \(d=1,\ldots,9\). Exchange the variable-side mates of
slot zero of colour \(d\) and slot \(d\) of that same colour,
using the initial label pair exchanged on the bits of \(d\)
for the latter slot and matching copies bijectively. Both
full column labels agree. Each original clause still sees
three distinct variables: their three colours \(j\) differ
irrespective of slot or permutation. Every variable has
degree three. Inventory is uniform and there is no padding.

**The shifts.** Modulo two the wires in each packet transmit
slot \(y=x+1\) to \(x\), including at all integral displacements
on this disc by the source integrality formula. The last row
is pinned to zero and column 0 is unused. Thus at each good
slot \(y>9\) the reduced network is a tensor product of subdivided
\(K_{3,3}\) components. Each of the nine edges uses two
identity vertices (the two packets at this slot). A packet
vertex is a product of those identities only **after reduction**.
For the final row, zero satisfies all the negative clauses and
the equalities.

An unused column **at both ends** would give the zero scalar
modulo two. This is exactly what the final modification avoids.
At every slot \(1\le y\le9\), precisely one of the nine
incidences of each block is broken into two free ends, the
other ends leading to unused slot-zero inputs. The two
remaining whole clauses forbid 111 on the three variables.
The broken clause sees two of those variables and a free bit.
Summing that free bit modulo two forces those two variables
to one. The third must be zero. Thus there is an odd number
of assignments. At an intact block the number is seven.
The global scalar is therefore one modulo two, so every
partially contracted factor is nonzero.

**A single-leg test that survives arbitrary internal sums.**
In a good block open any one Boolean wire and sum everything
else. The result, up to transpose, is
\[
                   \begin{pmatrix}4&3\\3&3\end{pmatrix}.
\]
Indeed for the two other variables there are three choices
other than 11, and 11 is allowed only when both fixed ends
are zero. This also covers wires on the subdivided edges.
The matrix is invertible modulo two. If a wire crosses between
clusters, the local table on *each* side must therefore have
rank two across that single leg versus the rest; otherwise
the open contraction would factor through a one-dimensional
space. Independent invertible changes preserve this property.
For any incoming leg of this kind the Boolean polynomial
on that block inside its cluster must have degree at least
one in its incoming variables. Otherwise the two slices of
that leg would agree. The reduced cluster is a product across
blocks in disjoint variables, including its other legs. The
maximum incoming degree adds on such products, since the
coefficient functions multiply on disjoint domains and are
nonzero simultaneously. This argument works also for bases
over a residue field extension. Thus at a cluster receiving
\(p\) good directed wires the degree is at least \(p/27\):
there are only 27 wires per subdivided block.

**Many crossing wires.** For each colour choose the matchings
from clause packets to variable packets at the \(L-10\)
good slots to obey the small-subset bound of Theorem 1
with shore size \(J\), by the same independent-permutation
argument. This is compatible with the row construction:
each slot's variable pool permutation can realize any
specified matching. Every partition as above cuts at least
half the good column wires by summing the internal bounds
over parts. This gives at least \(M(1-10/L)/4\ge M/6\)
for large \(L\). A cut wire is either ordinary or contributes
to the incoming count at its head. This proves Theorem 5.
\(\square\)

The theorem concerns whole packets and product basis changes.
At the shift itself, splitting a packet into its separate
identities gives tiny components immediately. At high orders
these identities are coupled again. A useful observation for
the next step is that for an intact block, after separating
one wire, the displayed matrix has determinant three. Thus
the neighbouring wires supply information in both directions
even after their shared variables have been summed.

## 4. Bypassing the obstruction simultaneously at all orders

**Theorem 6.** The permutations in Theorem 5 can be chosen
so that the very same packing admits joint contraction for
every retained shift and all required Taylor orders in
polynomial space and time of exponent \(O(M/R^{3/4})\).
Moreover the bound \(f+27k\ge M/40\) at shift one holds
even for partitions of the **parity halves** of packets:
one half holds the even rows and odd columns, the other
the odd rows and even columns. This stronger test concerns
the reduced network modulo two, in which the halves separate.
The algorithm works unchanged for arbitrary clause signs.
This is a comparison on a supplied packing, not a general
construction for arbitrary cubic inputs.

**Choice of permutations.** Round \(J\) up to \(D^4\)
where \(D\) is the ceiling of the fourth root of its previous
value. This changes the asymptotics by a factor \(1+o(1)\).
Use a four-coordinate copy index in \([D]^4\). At slot
\(y\) each pool permutation may change just coordinate
\(\alpha(y)=\lfloor(y\bmod8)/2\rfloor\), independently on
each line parallel to that axis. The row owners at \(x\)
therefore mix only coordinate \(\alpha(x+1)\).
The nine special mate exchanges are retained
and can just use the identity on the clause copy names before
exchanging their mates. These exceptional columns are left
as external Boolean bits in the algorithm.

We check the necessary expansion again; the unrestricted
permutation proof of Theorem 5 no longer applies. Work separately
for each **column parity** of one initial label pair, counting matching
edges with multiplicity. A cluster with at most \(M^{4/5}\)
names of each parity has a
set \(S\) of \(s\) names in one colour, counting both shores.
For each axis consider lines of that colour, containing
\(2D\) names including the shore bit. A line is heavy if it
contains more than \(D^{19/20}\) of these \(s\) names.
On light lines choose independent uniform matchings per
slot. At large \(M\) one can simultaneously guarantee on
every line that any subset of size \(l\le D^{19/20}\)
spans at most \(d l/100\) matching edges, where \(d\)
is the number of good slots of that axis and parity. Indeed for a
fixed set the upper bound on the probability of exceeding
this is \(2^{dl}(l/D)^{\lceil dl/100\rceil}\). Union bound
over \((2D)^l\) choices, all sizes and the polynomially many
lines works since \(d\to\infty\). These guarantees can also
be constructed without randomness: for a single axis use
the same successful list on all its lines. Enumerate at
most \((D!)^d\) choices, checking every subset of the
\(2D\) names. This costs \(2^{M^{15/64+o(1)}}\) and polynomial
space, and the required matchings can be realized by fixing
one pool permutation and choosing the other.

To bound the total heavy mass, take a uniform name in \(S\),
with coordinates \(X_0,\ldots,X_3\) and shore bit \(Y\).
For each axis \(j\), the mean log size of the occupied
line is \(H(X_j,Y\mid X_{-j})\). Summing over axes gives
at most \(\log s+4\) by dropping \(Y\) at cost one per
axis and then using the chain rule with fewer conditioning
coordinates. Hence the sum of the four probabilities of
being in a heavy line is at most
\[
  \frac{\log s+4}{(19/20)\log D}
       \ \le\ \frac{4/5+o(1)}{(19/20)(15/64)}<3.61 .
\]
On a heavy line use only the trivial internal bound
\(dl/2\). Since the four slot counts per parity are \(L/8+O(1)\),
the total internal edges over all clusters are at most
\((3.61/4+0.02+o(1))\) times the total number of good
column edges. Thus at least \(M/40\) column edges cross
for large \(M\). The single-leg argument of Theorem 5 still
applies since each reduced identity lies in one half. Merging
the halves back into whole packets is a special case of these
partitions.

**Regrouping the shifted network.** For each retained shift
\(t\) and \(i=v_2(t)\), put \(H=2^{\max(3,i+1)}\).
Split each packet into buckets: bucket \(z\pmod H\)
contains rows of residue \(z\) and columns of residue
\(z+t\). Use the same permutation of names for all shifts
as just constructed. In a fixed bucket the row owners mix
only axis \(\alpha(z+1)\), and ordinary Eq2 column wires
mix only axis \(\alpha(z+t)\). The graph of all ordinary
links between these buckets therefore stays within one
initial label pair, one residue and a fixed choice of at
least two of the four copy coordinates. Components contain
at most \(18D^2\) buckets, with \(M^{30/64+o(1)}\) ports.
This statement includes the links through every ternary
owner. Special exchanged columns number \(O(M/L)\); split
them and impose equality with external bits. The construction
works also when the two axes coincide.

For clarity, the transformation inside a packet is exact
modulo the prescribed precision \(P=O(ML/(2^iu))\).
Keep every interaction in its own aligned bucket unchanged.
For a row \(x=x_0+Hj\) and a column \(y=y_0+Hk\) in
different buckets, \(v_2(T+x_0-y_0)<\log H\). Expand
the crossing entry by the two-sided formula
[column bridge, (5) and (6)](column-bridge.md). With
\(s=T+x_0-y_0\), \(A=\mathcal C(T)/\mathcal C'(0)\),
the coefficient on \(j^d k^e\) is
\[
     \binom{d+e}d(-1)^d (A/s)(H/s)^{d+e}.
\]
Its valuation is at least \(1+d+e\), coefficientwise on
the integral disc. At each bucket give the row side and
column side separate moment lists. A single extra vertex
per packet takes the coefficient of the requested column
exponents in the product of the requested powers of the
row linear combinations. Thus no choice of routes is
communicated to another bucket. The vertex sums over all
routes with their multinomial coefficients. The combined
weight of the two sets of lists must be below \(2P\)
globally. Equal total multiplicities are necessary in each
packet and any such total above \(L\) can be rejected.

There are \(Q=2MH/L\) lists, and \(Q=M^{1-o(1)}\) with
\(Q\log M=o(M/R^c)\) for every fixed \(c\), since
\(H/L\le 2^{-u}\) for sufficiently large \(u\).
Allocate individual weights at cost \(O(Q\log M)\) in the
exponent. Partition coding as in [joint contraction](joint-contraction.md)
uses
\[
         O(Q+\sqrt{QP})=O(M/\sqrt u)
\]
bits in total. Each list can be charged \(O(L\log M)\)
bits individually by capping the total multiplicity at \(L\)
and naming at most \(L\) indices below \(2P\); take the
shorter of the two codes. The cap for a column list follows
from the row count in that same packet. The packet vertex
and each component need only \(M^{30/64+o(1)}\) time
exponent and incident bits: stream the physical bits, then
perform row extraction and the packet substitution in
\(2^{O(L\log M)}\) time per packet. The number of components
plus packet vertices and special wires is \(O(Q)\).
Digit and Taylor-degree choices over these vertices fit
the same allocation cost. The Boolean solver at scale
\(O(M/\sqrt u)\) now gives the claimed exponent. All
polynomially many node and coefficient calls fit this bound.
No change to the common Cauchy deformation is made.
\(\square\)

## 5. How far can regrouping alone go on a typical cubic input?

The preceding packing is special. Even at the origin, after
separating the exceptional columns its original graph splits
by slot and at most two axes. We now quantify a restriction on
extending **the algorithm's grouping test** to general graphs.
The proof combines the two-step graph description of
[shared labels, Lemma 1](shared-label-budget.md) with the
sampled predictors of [seed radius](seed-radius.md) and
the address edits of [shift window, Section 5](shift-window.md).
Here the labels can depend arbitrarily on the entire graph.
The important extra expense is describing the larger subword
used as input to predict a smaller one.

**Theorem 7.** Let \(M=6n,\ R=\log M,\ u=\Theta(\sqrt R)\),
\(L=2^{2u}\), \(k=\lceil\log u\rceil\). Fix constants
\(0<\delta<1,\ c,C\ge1\). Use three independent uniform
matchings of two sets of \(n\) vertices, conditioned on simplicity,
and subdivide each edge once. With probability tending to one
the following holds simultaneously for **every** packing in at
most \(cM\) slots and every choice of partitions of the owners
at the shifts. One slot holds both ends of one real incidence.
At each shift require real load at most \(CM^{1-\delta}\)
per group on each side. There is no fixed-pair label requirement.

Except for \(O_{\delta,c,C}(\log u)\) valuations \(0\le i<u\),
**every** shift \(t\) of that valuation has
\[
 \epsilon(t)=M^{-1}\sum_{\text{packets},z}\ell_z(t)\ \ge\ \eta>0 .
                                                               \tag{4}
\]
Here \(z\) is a residue modulo \(2^{i+k}\), and \(\ell_z\)
is the maximum size of a matching between real rows at \(z\)
and real columns at \(z+t\) that joins different groups within
the packet. The positive constant depends only on the fixed
parameters. Empty or one-sided buckets are allowed.

**Proof.** Put
\[
 A=\lceil1024c/\delta\rceil,\quad J_0=\lceil64/\delta\rceil,
 \quad m=A^{2J_0},\quad \eta=\delta/(8192m).
\]
Suppose there are at least \(2kV\) exceptional valuations,
where \(V\ge2m\) is a fixed integer so large that
\(4\sqrt{(\ln 2)\log c/(2V)}\le\eta\).
Choose \(V\) disjoint intervals of \(k\) address bits starting
at exceptional valuations, by taking the smallest available
one each time. At each choose a witness shift and grouping.
Number the nonempty groups using \(b=\lceil R\rceil\) bits
(there are at most \(5n\) owners). For one such level, fix the
packet and the lower \(i\) bits. The next \(k\) bits form a
digit \(z'\), and translation by \(t/2^i\) permutes the digits.
Denote this permutation by \(\tau\).

Write \(m_j\) for the real counts at the digits. Across the
row child \(j\) and column child \(\tau j\), remove the two
ends of a maximum conflicting matching. If both sides remain
nonempty they have one common name. Use this name on both
entire children on the respective shores, including fillers.
Otherwise choose zero for both. At most
\(2\ell+|m_j-m_{\tau j}|\) real names change, since in the
second case the matching saturates the smaller side.
These edited symbols may differ between incidences of one
owner. At the completed uniform slot law \(Q\), edited row
and column symbols have equal marginal laws given the packet
and lower digits, hence given any previous edited symbol pairs.
The original real incidence law on addresses is dominated
by \(cQ\).

The sum of the real edit probabilities (both shores) over
the \(V\) levels is at most
\[
  2V\eta+4\sqrt{V(\ln2)\log c/2}\le3V\eta .
\]
Indeed the sum of the conditional divergences of those digits
from uniform is at most \(\log c\) by the chain rule. For a
conditional digit law \(p\), the imbalance is at most four
times its total variation distance from uniform. Apply the
binary divergence bound and Cauchy-Schwarz. At least half
the levels have edit probability sum at most \(6\eta\).
Keep \(m\) of them. Thus the mean number of edits on a random
real incidence is \(E\le6m\eta<\delta/1024\).

**A small menu of codes.** All edited arrays of these \(m\)
levels, packet count, level indices and translations cost
\[
    O\big((1+cM/L)\,m b\,2^{u+k}+mu+R\big)=o(n)
\]
bits. This describes \(Q\) on the edited symbols without
describing any placement of real incidences. At each level
one name per packet and low prefix through the digit suffices.
For any subset of these levels use a noise channel that
independently keeps each symbol or replaces it by a uniform
\(b\)-bit word, with equal probabilities. Realizing any
specified edits on a word costs at most \(m+b\,\#\text{changes}\) in
all cases. Write \(e=m+bE\le\delta R/512\) for sufficiently
large \(M\).

Let \(X\) be an actual word at a uniform row owner (a uniform
real incidence has this marginal). For a set \(T\), let
\(H_T=H(X_T)\). The noisy edited \(Q\)-row marginal \(w_T\)
has actual mean log loss at most \(H_T+\log c+2e\).
In fact the edited real marginal costs its own entropy plus
at most \(\log c\) under \(Q\), its entropy exceeds the
original by at most \(e\) by describing edits, and undoing
edits through the noise channel costs at most \(e\).
The restriction \(w_T|_S=w_S\) for \(S\subseteq T\) has
mean log loss at least \(H_S\). Thus conditional completion
of \(S\) to \(T\) costs at most \(H_T-H_S+\log c+2e\).

Choose nested random samples \(S\subseteq U\subseteq T\),
of rates \(p,q/A,q\), respectively, with \(p=q/A^2\), by
independent thinning. For any adjacent pair of samples,
predict from the larger on one shore to the smaller on the
other shore. First apply the noise channel on the input.
For each requested symbol independently use its completed
conditional law on the input shore given the earlier selected
input symbols, then apply the noise channel on the output.
In bounding actual log loss retain the path through the true
edited words. Its two noise costs together are at most \(2e\)
in expectation. Averaged over the thinning, the remaining
cost is at most \(c\log(cM)/A\): under \(Q\) the two next
symbol marginals agree given the selected past, the sum of
input conditional entropies is at most \(\log(cM)\), and
real addresses have density at most \(c\). Null histories
can use a uniform predictor.

Predict from a row word on \(T\) through the **one actual
shared column** on \(U\) to the opposite row on \(S\), then
complete to \(T\) as above. Sum out the intermediate word
in the predictor, using its actual value only to bound loss.
For a uniform directed original edge (both directions equally
likely) both steps use uniform incidences. Let \(d\) be
the mean log loss of this two-step kernel \(K\), including
completion. With \(h(q)={\mathbb E}H_T\) we have
\[
 {\mathbb E}d\le h(q)-h(p)+2c\log(cM)/A+\log c+6e .
                                                               \tag{5}
\]

**Charging the inputs to the predictor.** For every fixed
choice of arrays and samples we have a graph subprobability.
Assign row words on \(T\) independently with law \(w_T\).
In the forward direction draw each of the three destinations
independently, giving vertex \(v\) of word \(z\) probability
\(K(z\mid x)/d_z\) from word \(x\), where \(d_z\) counts
destinations of that word. Discard nonpermutations. Use the
geometric mean with the reversed rule, sum over word lists
and mix uniformly over the menu, including at most \(4^m\)
nested samples. Total mass is at most one. Except with
probability \(2^{-n}\) on random matching triples, their mass
is at most \(2^n/(n!)^3\). Conditioning on simplicity preserves
high probability as in [shared labels](shared-label-budget.md).
On a realized choice, the negative log mass is at most
\[
 o(n)+2n(H_T+\log c+2e)+
       3n(d+\log n-H_T+1).
\]
Here the average of the two shore entropies is at least
\(H_T-1\) by revealing the shore bit. Comparing with
\(3\log(n!)-n\) gives simultaneously
\[
                H_T\le3d+4e+O_c(1).
\]
This step pays for a label **on the larger sample** at
every row. It permits choices made after seeing the graph.

Use the \(J_0\) successive pairs of rates from
\(1/m,A^2/m,\ldots,1\). For some pair
\(h(q)-h(p)\le R/J_0\) by telescoping. But
\(h(q)\ge(1-\exp(-1))(\delta R-\log C)\ge\delta R/2\)
for large \(M\), because a
nonempty sample contains a balanced symbol. Taking expectations
and applying (5) gives
\[
 h(q)\le3R/J_0+6c\log(cM)/A+22e+O_c(1)<\delta R/4 .
\]
This contradiction proves (4). \(\square\)

**Corollary 8.** Under Theorem 7, at each of the shifts in
(4), take \(T=t+2L\) on the source grid and precision
\(P\ge ML/(u2^i)\). Some group cut requires dimension
\(2^{\Omega(M)}\) for the integral polynomial substitution
of the crossing kernel, even after summing its signed
routings. Indeed [shift window, Theorems 4 and 6](shift-window.md)
give a minor of size at least
\(M\min(\eta,\sqrt{\eta\,2^k/u})/64=\eta M/64\)
whose determinant survives, and the induced substitution
through this degree needs at least two choices per pivot.
This is before physical assignment evaluation. The theorem
also excludes rescuing the aligned-bucket test by splitting
only \(o(M)\) exceptional wires, since each removed port
can hit at most one edge of the matching at that shift.

### Subpolynomially many groups

**Theorem 9.** In Theorem 7 replace the load limit by
\(CM\,2^{-B}\), where \(B=R/u^{1/100}\). With high probability,
except for \(o(u)\) valuations, every shift satisfies
\(\epsilon(t)>u^{-2/5}\), simultaneously for all the choices.
The substitution dimension in Corollary 8 at those shifts is
at least \(2^{M/(64u^{2/5})}\).

**Proof.** If at least \(u/\log u\) valuations fail, use
\(v=\lfloor u/(2k\log u)\rfloor\) disjoint levels. Keep them
all, so the sum \(E_0\) of real edit probabilities is
\(O(vu^{-2/5}+\sqrt v)\). The menu still costs \(o(n)\)
since the address arrays through the last selected digit
use at most \(v2^{u+k}\) names per packet. Use the same
\(b=\lceil R\rceil\) bits per name. Set
\[
        F=(b+\log v)(E_0+\sqrt v)+v .
\]
Thus \(F=O(R u^{3/5})\), using \(v=\Theta(u/\log^2 u)\).

Here are the needed refinements of (5). Let \(h(q),g(q)\)
be the expected actual row and column entropies at sampling
rate \(q\). Apply the input and output noise independently
with replacement probability \(1/v\) instead of \(1/2\).
On a sample of rate \(q\), specifying all true changes
has mean log cost \(O(qF)\): a change costs \(b+\log v\)
and unchanged positions cost \(O(1/v)\). This bound covers
the entropy of the original given the edited word and vice
versa. The mean log loss of the noisy marginal at either
shore is thus at most the corresponding entropy plus
\(\log c+O(qF)\).

For the one-step prediction use the completed conditional
distribution mixed equally with uniform at each predicted
position. To check its cost, expose the successive edited
pairs in the real and completed laws. Conditional on past
pairs the two completed next-symbol marginals coincide.
By the divergence chain rule and the binary divergence
bound, the sum over positions of the mean total variation
distance between the **real** next-symbol marginals is at
most \(\sqrt{2v(\ln2)\log c}\). This follows by comparing
each marginal to its completed counterpart. The bound still
holds conditioning on any subset of earlier input symbols
by convexity. Thus changing the target from the same shore
to the opposite shore costs \(O(qF)\) on average over a
rate-\(q\) sample, because the smoothed loss is between zero
and \(b+1\). On the same shore the total cost before thinning
is at most its edited entropy plus \(\log c+qv\) on average,
by domination and one bit per prediction. Thinning to \(q/A\)
keeps a fraction \(1/A\) of this cost. The input and output
edits add \(O(qF)\). Consequently a row-to-column step costs
at most \(h(q)/A+O(qF+1)\), and the reverse uses \(g(q)\)
in place of \(h(q)\). Taking \(A=1\) and first sending
the input gives \(g(q)\le2h(q)+O(qF+1)\).

Take \(A=32,\ p=q/A^2\). By monotonicity
\(g(q/A)\le g(q)\). Predicting twice, then completing the
smaller sample, and paying for the larger labels in the
graph description now gives
\[
 h(q)\le 3\left(h(q)-h(p)+3h(q)/32\right)+O(qF+1).
                                                               \tag{6}
\]
The subprobability comparison is simultaneous over all
nested sets, so the rates themselves need no encoding.

Maximize \(h(p)/p^{1/32}\) over \([1/v,1]\). At \(1/v\)
this ratio is \(\Omega(Bv^{1/32})\), by balance. Since
\(h(p)\le R\), the maximizer satisfies
\[
 p=O((R/B)^{32}/v)=O(u^{-17/25}\log^2 u).
\]
Thus \(q=1024p\) is allowed for large \(u\), and
\(qF=O(Ru^{-2/25}\log^2 u)=o(B)=o(h(p))\). Maximality gives
\(h(p)\ge 2^{-5/16}h(q)\). Substituting in (6) yields a
contradiction since \(2^{-5/16}>4/5\) (equivalently
\(5^{16}>2^{37}\)) and \(3(1/5+3/32)<1\).
The dimension assertion follows as in Corollary 8. \(\square\)

In terms of the proposed improvement, this rules out achieving
the \(O(M/\sqrt u)\) substitution bit budget by choosing
very fine groups of \(R/u^{1/100}\) label bits on these graphs.
The \(B=\Theta(R^{3/5})\) grouping test and algorithms that
use actual Boolean assignments before separating the substitution
remain open. Neither dimension bound is a time lower bound.

## 6. Reproduction

Run `python -B experiments/coupled_shifts.py` in the research
directory. The [JSON](../results/coupled_shifts.json) includes
source hashes. The small fixtures check distinct parts:

* The stock checks use two full alphabets and 2,482 exchanges.
  The compact discrepancy test uses two short clause copies with
  \(h=2\), all equality links present, and three feasible codes
  per direction. For each of two lengths and two normalizations
  the physical marked sum agrees with the zero discrepancy.
  All 16 discrepancies and all four aggregate truncation errors
  in each case are nonzero after scaling modulo \(2^{96}\).
  Eight larger parameter choices check the arithmetic budgets.
* For the directed expansion (3), three marked fixtures compare
  all sparse Taylor/weight/count terms modulo \(2^{96}\).
  Two four-slot copies with two simultaneous circuits also give
  780 direct comparisons with the transformed scalar. These
  last comparisons are evaluations, not interpolation.
* One complete cubic layout has 294,912 ports. The open-leg
  test enumerates all 27 cuts and tests the six invertible
  binary bases on the two-by-two matrix. A separate two-point
  per axis example checks ordinary connectivity within an
  initial label pair. At length 64 both parity halves connect
  all 288 names. Over 112 nonzero shifts of valuation below
  three, the 896 refined buckets have maximum component sizes
  36 or 72. The separate length-16 Cauchy test compares all
  200,704 coefficients in 6,272 crossing entries at resolution
  eight modulo \(2^{15}\), including both shift signs.
* The graph description test sums a directed subprobability
  exactly over all 4,096 pairs of word lists on two shores
  of size three, with independent permutations in three colours.
  It checks the edit inequality on 1,600 pairs of short ternary
  lists. Neither test samples the asymptotic graph theorem.

These routines use exact small enumerations, not an implementation
of the asymptotic Boolean solver or a Lean certificate.
