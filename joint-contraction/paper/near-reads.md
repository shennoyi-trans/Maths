# Summing the prefix and suffix on the same physical assignment

We continue [alternating reads](alternating-reads.md). All logs are
binary. These are mathematical arguments and finite checks outside
the Lean library.

The setting is a cubic SAT graph with \(n\) clauses and \(n\)
variables, three distinct variables at each clause. An occurrence
has its own Eq2 vertex with one shared Boolean bit, and two
subdivision incidences. Write \(M=6n,\ R=\log M\),
\(u=\lfloor\sqrt{R/64}\rfloor,\ r=2^u,\ a=2u,\ L=2^a\).
Use the [source polynomial](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
at \(T=t+2Lz\) with \(i=v_2(t)<u,\ D=L/2^i\). Precision is
\(P=O(MD/u)\) bits, including the full prescribed interpolation
precision. Use \(A=\mathcal C(T)/\mathcal C'(0)\). A real row at
\(x\) in a packet has output bit \(Y_x\) and factor
\[
       l_{Y_x}(f_x)=1-Y_x+(2Y_x-1)f_x,\qquad
       f_x=\sum_{y\ {\rm real}}\frac{A}{T+x-y}X_y.
\]
The SAT tensors on the outputs, the equalities on column ports
and the sum over physical assignments remain in force. We use
polynomial space throughout.

## 1. Two simultaneous partitions

**Lemma 1.** First partition the original owners, including the
Eq2 vertices, into \(O(M^{1/4})\) batches, each of load
\(O(M^{3/4})\) in real ports. There is a legal packing with the
standard alphabet and \(O(M/r)\) padded symbol loads in which
every packet uses a single ordered pair of batches: one for all
its rows, one for all its columns. There is no requirement that
the batches respect the group symbols. In particular one can
put both ports of each shared column in its variable's batch.

**Proof.** For each ordered batch pair \(b\) of size \(m_b>0\)
count the load \(x_{b,\lambda}\) of each ordered pair of full
words \(\lambda\). Write \(J=r^{2a}\le M^{1/16}\).
Choose independent full words at the original owners, one per
Eq2 vertex. For both the global and the batchwise squared load
discrepancies the expected sum of squares is at most
\(M+3M/r^a\) each. Distinct incidences can share only one end
and at most three others share either end. Disjoint incidences
have zero covariance. Fix labels by minimizing the conditional
expectation of the sum of both potentials as in the source.
This keeps even the global bound \(6M\) for large \(M\).
Give each word pair in class \(b\) identical padded height
\[
        H_b=L\left\lceil\frac{\max_\lambda x_{b,\lambda}}L
                                  \right\rceil .
\]
The total padded size is at most
\[
 M+J\left(O(M^{1/2})L+
     \sqrt{O(M^{1/2})\,6M}\right)=M+O(M^{13/16}).
\]
This uses Cauchy-Schwarz across classes, so tiny nonempty
classes are allowed. Use the source slot swaps in each class
separately. Each symbol receives exactly \(1/r\) of the padded
size at each coordinate on each side. The physical column bit
is the same even if its ports are in different packets. \(\square\)

Take a spanning tree of each component of the **subdivided**
graph. Components have \(5n\) vertices in total and maximum
degree three. Keep small components intact. In larger ones cut
bottom-up subtrees as soon as they have \(b=\lfloor M^{3/4}\rfloor\)
vertices, leaving \(O(M/b)\) cuts, and group pieces greedily
with load \(O(b)\). Thus in the large components we lose at
most \(6n'-5n'+O(M/b)=n'+O(M/b)\) incidences if there are
\(n'\) variables in those components. In fact the general
guarantee from this argument is **\(n+O(M^{1/4})\)** external
incidences. It charges at most one per non-tree edge, and
applies without the additional condition on Eq2 placement.
For the same guarantee with Eq2 attached to variables, do
the tree construction before subdivision on \(2n\) vertices
and \(3n\) edges and then attach them. We will use this
latter construction or the cycle version of Lemma 5.

## 2. A distance split with genuinely low cost on one side

Set \(k=\lfloor(2/5)\log R\rfloor\) and \(H=2^{i+k}\).
In every external packet call a read near
when \(x+t\equiv y\bmod H\), and far otherwise. At internal
packets keep all factors unchanged. Write \(N_x,F_x\) for the
corresponding two parts of \(f_x\). In particular the centre
shift is near whenever it is present. This test includes both
local and crossing entries in the old symbol grouping.

**Lemma 2.** All far reads together, with any prescribed set
of rows replaced by their near summands, need only
\(O(M/R^{1/20})\) bits of mode lists across the batch boundaries
at full precision. This estimate is uniform in the number of
far reads and applies on the whole disc.

**Proof.** Tile the columns by \(y=y_0+Hl\). A far tile has
\(\nu=v_2(t+x-y_0)<\log H\). The multiplier of the binomial
moment \(\sum_l\binom lb X_{y_0+Hl}\), over real columns, is
\[
       \frac{A H^b b!}
       {\prod_{j=0}^b(T+x-y_0-Hj)} .
\]
Its content valuation is at least \(1+b\). There are
\(Q=O(MH/L)=O(2^k M/D)\) tiles, with no charge per target
row. Allocate total cheap
weight per packet, discarding totals at least \(P\), and encode
the exponent lists as in [joint contraction](joint-contraction.md).
The bit bound is
\[
B_F=O(M/L+\sqrt{PQ})
     =O(M\sqrt{2^k/u})=O(M/R^{1/20}).
\]
A packet entry uses the
actual column assignment in the moments. Its row end expands
the product of the unselected rows in those modes, extracting
the designated list, keeping affine constants intact. Reject
any list of degree greater than the number of available rows.
Time per packet per assignment is \(2^{O(L\log M)}\) by
streaming. \(\square\)

## 3. Eliminate the prefix and let the suffix choose its representation

The following is an exact scalar algorithm, without marking the
physical assignment. In external packets replace each row factor by
\[
      (1-Y_x)+(2Y_x-1)F_x+(2Y_x-1)N_x.                   \tag{1}
\]
Let \(S\) denote the rows taking the last term. For each external
packet \(p\) with \(m_p\) real rows fix a reference mask \(R_p\),
possibly depending on the shift and all signs. Use the distance
\(d_p=|S_p\triangle R_p|\). The references indicate which reads
take the near term, **not** which clauses take the failure term.
In particular the rows of a single failed clause may differ.

**Theorem 3.** For arbitrary wiring and signs, use one packing
from Lemma 1 for all centres. Compute at full precision, for
every Taylor order, the sum of terms with
\[
              \sum_p \left\lceil\log\binom{m_p}{d_p}
                        \right\rceil \le B,\qquad
            B=\lfloor M/R^{1/20}\rfloor.                  \tag{2}
\]
This takes \(2^{O(M/R^{11/20})}\) time. The statement also
holds for any other filters on the per-packet counts evaluable
in polynomial time if the left side is \(O(B)\) on accepted
profiles. The reference can be chosen by a canonical test from
a polynomial-size list for each packet, for example closest
Hamming distance and then smallest index. In this version allocate
the index too and check the canonical test on decoding.

**Proof.** Guess the distances, indices and far weights per
packet. The log number of choices is \(O((M/L)\log M)\).
Send just the subset rank of the difference. Reject out-of-range
codes and noncanonical references. The receiving row batch
knows the exact positions in \(S_p\), inserts \(2Y_x-1\)
there and takes the far mode coefficient of the remaining
product. The sending column batch inserts
\[
    \left(\prod_{x\in S_p}N_x\right)
    \prod_{y_0,b}\left(\sum_{l\ {\rm real}}
                  \binom lb X_{y_0+Hl}\right)^{e_{y_0,b}}.
\]
It uses the same bits for near and far factors. Neither the
targets of individual near reads nor the order of far reads
are sent. A batch inserts all its original vertex constraints
and all its internal packets and sums all local assignments once.
Multiplying the two expressions and summing the indices is
the multivariate substitution in (1), even around cycles.

The total length is \(O(B)\) by Lemma 2. Each nonempty packet
touching a batch has at least one real port there and has at
most \(O(L\log M)\) bits, including the unbounded partition
code. Thus maximum degree is \(M^{3/4+o(1)}\). Each batch
oracle costs \(2^{M^{3/4+o(1)}}\) operations, by assignment
enumeration, streaming packet extraction, then ordinary Taylor
convolution. Allocate one Taylor degree and one binary digit
per batch at cost \(O(M^{1/4}\log M)\) bits. Reduce the Boolean
network of these digits at scale \(\Theta(B)\) by
[hidden sum, Proposition 1](hidden-sum.md). Its precision is
at most the total code length plus one. The degree is below
the scale to the power \(9/10\), and the exponent is
\(O(B/\sqrt{\log B})\). This proves the claim. \(\square\)

**Corollary 4 (complete tails in either direction).** On a
given packet use any specified order of rows, and a reference
consisting of its initial segment of any length. Permit also
complements of all such references. Then (2) covers all masks
differing from these choices in a total of
\(O(M/(R^{1/20}\log R))\) positions, adjusting the constant
in (2). In particular *every packet may change over at a
different row*, and the number of near reads and far reads
can both be linear. To prove the bound, use
\(\prod_p\binom{m_p}{d_p}\le\binom M{\sum_p d_p}\).
The switch location itself costs \(O(\log M)\) bits per packet.
There is no enumeration of the physical assignment of a prefix
before summing the suffix. For example, when all clause rows
are external and signs fixed, selecting just one near row in a
clause forces the failure term after the clause output sum.
The two remaining factors may still take any remaining allowed
affine choices.

## 4. Use the clause tensor before specifying the mask

**Lemma 5.** One can arrange that every external row is a clause
row, and all but \(O(M^{1/4})\) clauses have at most one external
row. At every nonexceptional clause with one external row write
\(D_C\) for the product of the two internal failure literals. If
\(b\) is the forbidden bit at the external row and
\(\epsilon=2b-1\), the exact clause contribution is
\[
    1-D_C(1-b+\epsilon F_x)-\epsilon D_C N_x.             \tag{3}
\]
No splitting of the two internal literals is necessary.

**Proof.** In the original graph use a perfect matching. For
each subset of clauses its \(3s\) incidences have at least \(s\)
neighbours, so the usual alternating path search suffices. The
complement consists of cycles. Split long cycles into segments
of \(O(M^{3/4})\) vertices, with \(O(M^{1/4})\) broken cycle
edges total, and bundle short cycles and segments greedily.
Attach Eq2 vertices at their variables. There is at most one
external matching edge per clause, and only clauses incident
to broken cycle edges can have two or more external positions.
Apply Lemma 1 after this grouping. Summing the satisfying row
outputs gives (3). \(\square\)

There is a further exact freedom even at **middle Hamming
weight**. For each packet order its external rows and split
the order into runs of length at most \(g=\lceil R^{1/20}\rceil\).
Use consecutive groups of size \(g\) and one possible remainder.
Allow each run to choose either of **two entire row masks**
independently. These choices need one bit per run. Thus every
combination, even with half the positions selected in each run
and the choice varying between every pair of adjacent runs, costs
\(O(M/g+M/L)\) bits. The same proof as Theorem 3 applies.
If the two masks coincide, use a unique code. One can use any
constant number of options, or an arbitrary polynomial-time
recognizable set of \(2^{O(g/R^{1/20})}\) options with a
ranking procedure for larger \(g\). This conclusion treats a
family of near masks, not every middle-weight choice.

### Allowing arbitrary subsets inside selected batch unions

One can add a second freedom to the run test. Process the
external packets in a fixed order. If a packet has a mask
outside the run test, attempt to join its two batches, retaining
a total port cap \(M^{4/5}\) per part. Join feasible pairs of
distinct parts. Record only the indices at which the join
actually happens. Internal packets, including ones becoming
internal later, can use their complete numerical factors with
the required mask test applied inside the part. On a refused
packet the parties may communicate a general mask. This works
for the sum over all choices in which the **total number of
rows** in refused packets is \(O(B)\). No bound on the number
of unrestricted internal masks is needed.

Indeed, guess and replay the at most \(O(M^{1/4})\) joins.
At a recorded join require a failing test, at an unrecorded
feasible join require a passing test. At the other distinct
pairs allow either, charging all real rows of the packet for a
failure. Such a pair remains split. Guessing the failures here
costs one flag per packet. At the same-part steps make no test.
These instructions reconstruct each term once, as in
[shared differences, Theorem 10](shared-differences.md).
For an internal packet under a mask restriction enumerate masks
inside the packet on the shared physical assignment. For
unrestricted ones use the original row product. The larger
part degree and oracle exponent are \(M^{4/5+o(1)}\), still below
the digit threshold. Thus the cost stays within Theorem 3.

## 5. An exact pivotal prefix test for the original charge

There is a separate calculation for the earlier charge
\(C=\sum\min(a',b')\) of [alternating reads, Proposition
10](alternating-reads.md), where \(a',b'\) are difference
indices, not physical bits. Use the original crossing test
and the original tile step \(2^{i+1}\). Put
\(W=\lfloor MD/R^{3/5}\rfloor\). An original local entry can
cross the batch partition of Lemma 1. Consequently a prefix
computed on symbol groups cannot simply be followed by a
suffix computed on those batches. We give two precise ways
around this compatibility issue.

**Theorem 6 (free suffix inside coarsened groups).** Split the
\(u\)-bit symbol at coordinate \(i\) after its first
\(\lfloor u/2\rfloor\) bits. Call the resulting prefix the
coarse name. Group endpoints by this name throughout. Order all
rows in packets with two different coarse names first, followed
by all other rows. For any integer \(1\le q\le W\) the entire
contribution whose first cumulative charge at least \(q\)
occurs in the second section fits the target time at full
precision. The two sections may be arbitrarily ordered
internally. One can even compute the contribution for each
particular pivotal row in the second section.

Indeed subtract the contribution with all charges totalling
below \(q\) from the contribution with first-section charge
below \(q\). For a single pivot use the analogous two nested
prefixes just before and through that row. The first section
uses the two channels of [alternating reads, Corollary
9](alternating-reads.md), with weights \(j\) in place of
\(\omega_j\). All original local entries are local to the
coarse name. In a packet of the second section, compute all
factors on a **single** assignment without any communication.
For marked rows expand the two-sided finite differences with
the charge marker, for unmarked rows restore the original
kernel exactly. A single marker truncated below \(q\) suffices.
Degrees and digits may be allocated per group. The padded
load bound is \(O(M/2^{\lfloor u/2\rfloor})\) per coarse
name. The communication estimate and second solver in the
cited proof therefore apply with only a constant-factor
change in the exponent. No prefix assignment is guessed
globally.

At uniform ordered word inventory this suffix can be very
small. With \(r'=2^{\lfloor u/2\rfloor}\), only \(1/r'\) of
padded slots agree in coarse name at a given coordinate.
Allowing arbitrary unions of \(r/r'\) fine names per coarse
name does not change this fraction. We next change the label
distribution while preserving the three packing conclusions.

## 6. Making a long unrestricted suffix for every shift

**Theorem 7.** For every cubic input, in deterministic polynomial
time one can construct one packing such that at **every** level
\(i<u\) the second section of Theorem 6 has at least
\(5M/6-o(M)\) real rows. At least \(5M/6-o(M)\) rows there
are in packets with two distinct fine names at level \(i\).
All three source packing conclusions hold, including the
padded symbol load bound. This is a nonuniform pair law. We
do not assert the auxiliary squared deviation bound about
the uniform ordered pair law.

**Proof.** Use the matching and cycle partition in Lemma 5.
Alternatively use the spanning-tree batches after Lemma 1.
Either caps the number of external incidences
at \(n+O(M^{1/4})\). Give each batch an independent uniform
word of coarse symbols, and every owner its own independent
uniform word of remaining bits. Concatenate at each coordinate.
Partition incidences into two pools, internal and external.
For each pool let \(N\) be its size. The marginal law of a
full pair in the external pool is uniform. In the internal pool
it is uniform on pairs with identical coarse words. **Each
law separately is invariant under every coordinate swap**.

In each pool write \(X_\lambda\) for the count of an ordered
pair and \(\mu_\lambda\) for its law. Minimize
\[
          \sum_{\rm pools}\sum_\lambda
                   (X_\lambda-N\mu_\lambda)^2 .
\]
An incidence depends on at most two batches and the two
owner seeds. Its seeds are disjoint from all but \(O(M^{3/4})\)
other incidences. Summing covariances as in Lemma 1 gives
expectation \(O(M^{7/4})\). Conditional expectation is
polynomial since one seed has at most \(r^a\) values and
an incidence pair involves at most eight seeds. Thus every
pair count differs from its prescribed mean by \(O(M^{7/8})\).
In each pool pad **the support of its own law** to the maximum
count there rounded up to a multiple of \(L\). Empty pools are
omitted. The resulting sizes are
\[
                   N+O(J(M^{7/8}+L))=N+O(M^{15/16}).
\]
The support is a union of complete swap orbits. Thus the
source packet construction works verbatim on it. Its uniform
law has uniform single-symbol marginals on both sides, so
padded symbol loads are \((1+o(1))M/r\). All internal packets
stay in the second section for every coordinate, and the
fraction of padded internal positions with equal fine names is
exactly \(r'/r=o(1)\) at each coordinate. This proves both
counts. \(\square\)

This changes the communication budget for the original charge:
the entire suffix is free **even at the full working precision**,
and \(C\) there is unrestricted. It does not force that a term
reaches \(q\) late. The external matching can still carry enough
charge to cross early. The next test addresses that case.

## 7. The first section alone changes the unmarked cubic answer

Here and below an unmarked answer on a disc means its actual
polynomial in the interpolation variable, with all cost, degree
and subset markers removed. We test it at an order required by
the source interpolation. We do not assert a change in the
value at zero after summation over discs.

**Theorem 8.** There are connected simple cubic inputs on which
one can use the rule of Theorem 7, with the padding modification
below, and **one signing** such that the following holds. Take
\(t=L/2+1\). For every integer
\[
                  1\le q\le\lfloor ML/(10^4 u)\rfloor         \tag{4}
\]
the omitted sum with first-section charge at least \(q\) has a
nonzero coefficient modulo \(2^P\), where \(P\ge ML/u\).
This covers \(q=W+1\) eventually. The location of this first
nonzero coefficient is exact. The proof works for any family
with a linear number of external incidences in the batches.

**Availability of the first section.** For example use the
graphs from [shared differences, Theorem 12](shared-differences.md).
At most \(n/2+O(n/\log n)\) clauses have all their variables
in one batch for *every* allowed partition. With columns attached
to variables, there are therefore at least \(n/2-o(n)\) external
incidences, regardless of where their clause owners are placed.
Use the labels of Theorem 7. Double the padded height of both
pools, filling real positions only below \(L/2\). For precision
about the orientation convention, if an ordered pair has height
\(2H'\), take \(2H'/L\) copies of each **initial ordered pair**
in its support. At any fixed address the slot swap permutes
the entire support. Thus every pair has exactly \(H'\) positions
below \(L/2\), enough for its actual load. The total padded mass
is \(2M+O(M^{15/16})\) and padded symbol loads are below
\(3M/r\). Only \(O(M^{15/16})\) holes remain below the halfway
point. At coordinate zero the fraction of coarse agreements in
the external support is \(1/r'\). It follows that
\(\Omega(M)\) external first-section rows lie at
\(L/4\le x<L/2\). This modification also preserves the
second-section conclusion of Theorem 7.

**The order and signs.** Put \(j_x=\lfloor x/2\rfloor\) for
rows in the first section and zero elsewhere. Write \(J_d\)
for the sum of the \(d\) largest such capacities, \(J_0=0\),
and put
\[
                  d=\min\{s:J_s\ge q\}.
\]
Then \(d\le\lceil8q/L\rceil\) for sufficiently large sizes,
since linearly many capacities are at least \(L/8\).
All charged rows are clause rows. At each clause designate
one of largest capacity, breaking ties with a fixed global
order on rows. Forbid the word with a one there and zeros
elsewhere. Its factor at the summed row outputs is exactly
\[
                 1-f_* (1-f_1)(1-f_2).                    \tag{5}
\]
Consequently a nonconstant monomial must contain the designated
row, and has sign \((-1)^s\) for \(s\) chosen rows. This
signing is independent of \(q\).

All real differences are smaller than \(t\). Every row form
has zero constant at the centre, also termwise in the finite
differences actually used, since binomial indices beyond the
real prefix vanish. Each positive unit of **read count** costs
at least one Taylor order. A first-section row has charge at
most \(j_x\), so through order \(d-1\) the omitted sum is zero.
At order \(d\) it must use exactly \(d\) first-section rows,
all of positive charge. Equality factors are constants one.
There is no interference from extra local reads or higher
Taylor derivatives. This uses \(J_{d-1}<q\), even for a term
containing several reads in one clause.

**Survival after summing all physical bits.** Remove the common
scalar \((-2Lc_t/H_0)^d\), with
\(c_t=\mathcal C'(t)/\mathcal C'(0)\) a 2-adic unit and
\(H_0=\operatorname{lcm}(1,\ldots,L)\). The resulting kernel
is \(H_0/(t+x-y)\). All denominators on the lower half are
positive integers at most \(L\). Their differences on real
prefix indices, including holes treated as zero bits, are
integers. For a fixed set of \(d\) rows and fixed assignment
the first-passage proof of [alternating reads, Proposition
10](alternating-reads.md) gives a common weak sign \((-1)^q\)
after summing the **entire tail**. In detail a row of index
\(j\) has coefficients at minimum \(m\) of weak sign
\((-1)^m\). For column degree \(b>m\) this is the single
row difference \(m\); for \(b=m\) it is the tail starting at
\(m\). For a pivotal row the same tail starts at the required
deficit, for all column indices at least that deficit. The
integral remainder of \((1-y)^j\) has this sign on \(0<y<1\).
The product of preceding signs and the pivotal sign is
\((-1)^q\). Later rows restore the positive kernel. No
assignment averaging is used in this sign test.

The top \(d\) rows are allowed by (5), by the consistent tie
order. At the all-ones assignment each such row has a crossing
column of its own index, namely its own occupied slot. Thus
all charges from zero to capacity are available with strict
sign after the corresponding tail sums. Filling the preceding
rows to capacity gives a strictly nonzero part. Every other
allowed set and assignment has the same weak sign.

**Height.** Each mixed difference has absolute value at most
\(2^{a'+b'}H_0\). Summing with the two binomial factors and
all real columns bounds the absolute row sum by
\(LH_0 3^{L/2}\), since \(j_x,l<L/4\). This includes local
entries as well. The log of the resulting nonzero integer in
absolute value is bounded by
\[
            M+M/2+d(\log L+\log H_0+(L/2)\log 3)
                    \le 2M+4Ld .
\]
Use the dyadic central-binomial induction
\(\log H_0\le2L\) for the power of two \(L\).
Restoring the common scalar adds at most \(d(a+1)\) to
valuation. Thus valuation is at most \(2M+5Ld\le
2M+40q+5L<ML/u\) for large sizes in (4). The order \(d=o(M)\)
is within the requested Taylor window at this odd node.
This proves the claim at full working precision. \(\square\)

### What changes at an individual assignment?

The proof has an exact refinement. For a fixed assignment,
the available charge of a row is the smaller of its row index
and the largest index of a one in its crossing column tile
(zero if none). Equal signs in the grouped column sum mean
there is no further loss. At the leading order of Theorem 8
one must also enforce (5). Merely taking the largest available
capacities independently can fail when the designated row has
lost more capacity than its neighbours. A constant-size
per-clause maximization, keeping the designated row mandatory
for every nonempty subset, followed by a count convolution
computes the true maximum. A selected row with no positive
capacity cannot appear at this order. The fixed-assignment
contribution is nonzero over the rationals exactly when the
maximum at size \(d\) reaches \(q\).

## 8. Recover the missing coefficient and a whole band beyond it

The first-section obstruction above has a useful feature:
activating a row there uses one unit of Taylor order but need
not send a single bit about that row. We now keep the first
section unrestricted while charging certain uses of the second.

**Theorem 9.** Use the cycle arrangement of Lemma 5 for
Theorem 7, including the optional doubled height in Theorem 8.
For each shift \(t\) let the first section be the packets with
distinct coarse names there. At every Taylor order and full
precision we can compute the joint polynomial in the first
section charge and the number \(j\) of row forms taken in
the second section, through
\[
                     j\le b_*=\left\lfloor
             \frac{M}{R^{1/20}\log R}\right\rfloor .           \tag{6}
\]
Arbitrary signs are allowed. The time is \(2^{O(M/R^{11/20})}\)
and space polynomial. Section 9 gives a smaller statistic when
the internal packets are further organized by batch and role.

**Proof for (6).** A first-section row is necessarily an
external clause incidence, and all but \(O(M^{1/4})\) clauses
have at most one such row. Mark the second-section forms before
expanding the SAT output polynomials. Each clause and variable
is a constant-size sum of squarefree row products. The charge
marker on first-section forms means to keep the local part
unchanged and replace each crossing entry by its two-sided
expansion with the indicated powers of the marker. This is
entrywise integral. No charge is sent on the first section.

Separate the packets into groups of total real-port load
\(O(M^{3/4})\), in number \(O(M^{1/4})\), without dividing
a packet. Place each incidence bit at the group containing
its clause-side packet. Each first-section packet therefore
has **all** its bits. If a clause has a first-section row,
place that clause at its packet. With only one such row this
leaves no original wire to its first-section computation.
Exceptional clauses have at most three first-section rows.
Send their selected subsets explicitly, or guess all choices
at these clauses globally, at cost \(O(M^{1/4})\) bits.

For the remaining owners, including all equality factors, use
separate batches of \(O(M^{3/4})\) owners. Choose each local
monomial just once at its owner. Send the subset of selected
second-section rows to the respective packet groups. For
second-section packets use the union formula from
[dense common Cauchy, Section 6](dense-common-cauchy.md):
for a prescribed set \(S\) of selected rows expand their
product in squarefree column monomials, indexed by the union
\(A'\) of their column positions, using the Boolean equations
before identification. Then \(|A'|\le |S|\). Send this subset
to the groups owning the bits. At each bit owner multiply the
actual bit once for every request, *including if the bit was
also read arbitrarily many times in its first-section packet*.
The per-packet coefficients can be obtained by inclusion-exclusion
in \(2^{O(L)}\) polynomial operations. Constants, signs and
subset choices at owners are summed on the same assignment.

Both transmitted subsets together have size at most \(2j\)
on lists of total length \(O(M)\). Allocate the sizes per
ordered pair of groups and rank the subsets on those lists.
Self messages can either be retained locally or routed through
copies linked by Eq2. The total length is
\(O(M^{1/2}+j\log(2+M/j))=O(M/R^{1/20})\), with zero
entropy cost at zero. An individual entry is evaluated by
enumerating local choices and actual bits, followed by packet
products and polynomial convolutions in a constant number of
variables. Its exponent is \(M^{3/4+o(1)}\). The degree is
\(O(M^{3/4}+M^{1/4})\) by the assignment of owners, packets
and bits. Use the same degree allocation and digit reduction
as in Theorem 3. \(\square\)

**Corollary 10 (first passage on the other side).** Suppose
no real difference reaches the disc centre, as in Theorem 8.
Use this corollary at the odd centre of Theorem 8, with its
lower-half placement, so all charged finite differences have
zero constant as well. For an integer \(q>0\) set
\(d=\min\{s:J_s\ge q\}\), or
infinity if no such \(s\) exists. At **every order through
\(d+b_*\)**, Theorem 9 computes the full tail whose first
section charge reaches \(q\). Indeed at least \(d\) first-section
forms are necessary, and all row forms have zero constant.
In particular this computes the very coefficient proved nonzero
in Theorem 8. When \(q\le W\), add the contribution with
first-section charge below \(q\), computed by Theorem 6.
The result is the complete unmarked jet through \(d+b_*\).
If \(d=\infty\) the tail is empty. Use \(q=W\) for the
stated algorithms. At the scale in Theorem 8 this extends the
unconditional low jet by an additive \(\Theta(M/R^{3/5})\)
orders, not by a new power of the log.

**An exact larger region at all orders.** For the same packing
use \(q=W\). The full-precision sum on the disjoint union
\[
      \{C_{\rm first}<q\}\quad\cup\quad
      \{C_{\rm first}\ge q,\ j\le b_*\}                       \tag{7}
\]
has the target time and space bounds, even at centres with real
hits. In the latter case the zero-constant implication for
Taylor orders need not apply. The two computations need no
joint enumeration of prefix assignments, and their common
physical wiring is unchanged.

## 9. Only two kinds of access to the internal batches need be charged

**Theorem 11.** With the cycle construction there is a single
packing satisfying Theorems 6–9, including the long suffix.
In (7) at any retained shift one can replace \(j\) by the sum
of two counts:

1. internal clause forms at a clause with an external position,
2. forms taken in the variable-side packets of the matching
   positions whose clause ends are external.

Exceptional cut edges of cycles can be handled separately.
In particular a variable with two internal cycle positions
and one external matching position is charged **only** for
the latter position. It can use both cycle forms, including
their quadratic term, without any charge. Untouched clauses
also have no charge.

**Packing.** Finish the matching and cycle partition first.
Call an edge external if its two original owners are in different
batches. Treat every external clause incidence in the common
external pool of Theorem 7. All other incidences are internal.
Split the internal pool by batch and into the following roles:
clause ports, variable ports belonging to external edges,
and variable ports belonging to internal edges. Within the
second role separate the \(O(M^{1/4})\) cut cycle edges.
These classes are fixed before sampling labels. The common
coarse word inside each class is fixed by its batch, so it
is unnecessary to balance the whole global support there.
Use independent fine words (remaining bits) for the owners.
The ordered fine pair support per class has
\(J_f=(r/r')^{2a}\le J\) entries, and all are equiprobable.
The sum of the within-class fine-pair potentials has expectation
\(O(M)\) by Lemma 1. Minimize it together with the global
external potential scaled by \(1/\lceil M^{3/4}\rceil\). Thus the external
estimate of Theorem 7 remains valid. Rounding inside classes
now costs at most
\[
         O\big(J_f(M^{1/4}L+M^{5/8})\big)=o(M).
\]
For the padded marginal estimate one must also balance the
actual coarse batch loads. Include the sum over coordinates,
coarse names and shores of squared deviations of internal
loads from their uniform means, with multiplier
\(1/(a\lceil M^{3/4}\rceil)\). Its expected scaled cost is \(O(M)\) because
a batch has \(O(M^{3/4})\) ports. Each deviation is therefore
\(O(\sqrt a M^{7/8})=o(M/r)\), and the rounding overhead
is \(o(M/r)\) even in one symbol. Within a batch the completed
fine marginal is exactly uniform. Padding the lower half as
in Theorem 8 doubles all these estimates and remains within
the three packing bounds. Equal fine names occur in only
\(o(M)\) internal slots at each coordinate.

**Communication.** Every external packet is a separate
calculation on all its own shared bits. It knows which of
its rows belong to the first section (all or none) and
includes the first charge marker when required. At each
nonexceptional external clause, sum the clause output
**at this packet**. With the two internal literal factors
expanded, a prescribed subset of internal reads leaves an
affine polynomial in the external form, including the
constant when permitted. Send just this subset to the
batch of the two internal rows, which inserts their actual
forms. Untouched clauses are summed inside their own batches.
At a clause with multiple external positions guess the
whole chosen monomial, and handle all its positions directly.
The number of such clauses is \(O(M^{1/4})\).

All variable factors stay in their batches. The only
unavailable inputs there are shared bits of external edges.
By the role split these occur **only** in the variable
packets of the second count and the cut-edge packets. For a
chosen subset of rows in each such packet, form its Boolean
union expansion as in Theorem 9 and request the resulting
bit subset from the external clause packets. This uses at
most the number of charged variable reads plus \(O(M^{1/4})\)
requests. One may instead enumerate all cut-edge bit values
and enforce equality once. For each external packet its
actual assignment answers all requests and simultaneously
supplies the affine clause factors. This is also valid when
the external packet happens to have equal coarse names:
its physical placement is external even if its charge is
zero. Sum all internal bit assignments jointly within a batch.
Group the external packets by real size as in Theorem 9.
The subset codes, digit costs and degree bounds of that
proof apply. The first branch of (7) is still computed on
coarse groups, since every internal packet has one coarse
word. \(\square\)

A useful additional case is obtained by taking a reference
subset of the charged clause rows and a reference **union**
of the requested external bits, sending only flips. For a
prescribed union \(A'\) the packet coefficient is evaluated
by inclusion-exclusion at the variable batch whatever its
size, at cost \(2^{O(L)}\) per monomial selection. Therefore
the sum over terms at combined Hamming distance at most \(b_*\)
from these two references has the same bound, even when
both actual transmitted sets have linear size. This last
test acts after the Boolean union expansion. Choosing empty
references covers every term of the second branch of (7)
with the new statistic. To avoid double counting use the
union test as a replacement, not as an extra summand.

**Remaining issue.** When a first-section charge reaches \(W\)
and the two subsets above have high combined coding cost, the
general bound remains \(2^{O(M/\sqrt R)}\). Neither their
independence nor the ability to discard their joint sum has
been assumed. The next problem is to combine the two subsets
*before* coding, using their joint dependence through the
external packet and the quadratic equality factors.

## 10. A single clause bit and a sharp limit on the free suffix

**Proposition 12 (local summation before communicating).** In
Theorem 11 one bit per ordinary split clause is sufficient even
with both counts marked, for arbitrary signs and all orders.
More precisely, put \(D_C(v)=l_{b_1}(vf_1)l_{b_2}(vf_2)\)
on the internal side and \(m=l_{b_3}(f_3)\) on the packet
side, with the first-section charge included in \(f_3\)
when applicable. Use
\[
  1-D_C(v)m=
     (1-D_C(0)m)\cdot 1 + (-m)\cdot(D_C(v)-D_C(0)).        \tag{8}
\]
Each product has packet part first. \(D_C(0)\) is a known
zero or one. Bit one selects the second product and collects
**all** nonempty internal read subsets in a single polynomial.
There is no cost in this bit for distinguishing the two
singletons from the pair. If the unmarked answer is wanted,
replace \(D_C(0)\) in both places by any fixed integral
reference, even a polynomial, with the obvious change in the
meaning of the bit. For the support test keep \(D_C(0)\).

Thus for any two fixed references for these bits and the
variable-side union bits we can compute all contributions at
combined distance at most \(b_*\) from the references, with
first-section charge unrestricted, or restricted to \(\ge W\).
With zero references this region contains the corresponding
terms of (7) under Theorem 11. Outside the zero-reference
ball, cost in this bit representation is charged only once
for using both internal literals. In particular the entire
summand indexed by bit one at every ordinary split clause
and any fixed union is computable at target time. The proof
uses the same subset lists and keeps the \(v\) degrees in the
local products. If \(m\) and \(D_C\) each take two different
values over the rationals on their respective independent
assignments, zero bits in a one-product representation do not
suffice: a two-by-two evaluation determinant is, up to sign,
the product of these two differences. This test is local.

**Theorem 13 (sharpness of the free fraction).** Fix \(c>0\).
There are connected simple cubic inputs for which **every**
partition of original owners, including Eq2 owners, of maximum
real port load \(CM2^{-cu}\) per part leaves at least
\(M/6-O_{c,C}(M/u)\) real subdivision incidences between parts.
Consequently at every level, for every legal packing and
coarsening obeying this load bound, the free suffix consisting
of whole packets internal to a part has at most
\(5M/6+O_{c,C}(M/u)\) real rows. This is a statement about
localizing **both physical ends** of each incidence. It allows
arbitrary choices after seeing the graph and all signs.

**Proof.** Take the random three-matchings model used in
[shared differences, Theorem 12](shared-differences.md),
before subdivision. We verify the following simultaneous
small-set estimate for all \(s\le CM2^{-cu}\): every set of
\(s\) original vertices spans at most \((1+K/u)s\) edges,
with \(K\) a sufficiently large constant. For fixed sizes
\(x,y\) on the two shores with \(s=x+y\), select the vertices
and \(j=\lceil(1+K/u)s\rceil\) of the \(3x\) outgoing ports.
By independence of the three matchings and sampling without
replacement within a matching, the probability of all hits is
at most \((y/n)^j\). Summed over the vertex choices and all
shore sizes this gives at most
\[
        \binom{2n}s 2^{3s}(s/n)^j
               \le (16e_{\rm nat})^s(s/n)^{j-s}.
\]
For large \(u\), \(\log(n/s)\ge cu/2\). Choose \(K=32/c\)
so the displayed bound is below \(2^{-s}\) uniformly.
At each fixed \(s\) it tends to zero since \(j-s\ge1\).
The geometric tail gives the estimate with probability tending
to one. Simplicity has positive limiting probability and
connectivity holds with high probability by the cited argument.

Apply the estimate to the original vertices in each part.
At most \(2n+O(n/u)\) of the \(3n\) original edges have both
ends in one part. Every other edge necessarily loses at least
one of its two subdivision incidences whatever the placement
of the shared Eq2 vertex. Each completely internal packet
uses only unlost incidences. This gives the claim. \(\square\)

**Consequence.** Prefix length alone is an inadequate proxy
for the residual complexity. For these inputs the closed
suffix of Theorem 7 has the best leading fraction attainable
under this load requirement. The remaining algebraic task is
the joint sum of the two bit sets in Proposition 12, not finding
a partition making all but a vanishing fraction of the original
ports internal. The theorem does not bound the cost of that
joint sum.

## 11. Reproduction and scope

Run `python -B experiments/near_reads.py` at the research
root. The [script](../experiments/near_reads.py) writes
[exact results and hashes](../results/near_reads.json).

* A complete reduced stock of 1,114,112 positions tests the
  two swap-invariant supports. The near/far substitution is
  compared to direct reads for 768 row and column assignments
  and all 12,288 associated masks at three shifts.
* Three lower-half fixtures of length 16, including missing
  positions, compare the leading-order sign and the
  assignment-dependent capacity test on 3,840 pairs of a
  Boolean assignment and a positive threshold. The fixtures
  work with the scaled derivative kernel. Higher terms do not
  enter the leading order by Section 7.
* Two four-cycles joined by a matching give a connected
  simple trivalent graph on four clauses and four variables.
  Each of three signed shift trials compares 4,096 shared
  assignments with two local summations, one by internal
  row subsets and one by (8). All 13 marked layers agree in
  each trial modulo \(2^{112}\). The variable-side Boolean
  union coefficients are obtained by inversion over subsets,
  independently of the direct contraction. Removing terms
  with more variable-side matching reads than requested bits
  changes all three numerical totals. These fixtures test
  the algebra, not the asymptotic packing thresholds or
  practical run time of the large recursive solver.
