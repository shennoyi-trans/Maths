# Summing both ends of a matching before sending a message

We use the model and notation of [near reads](near-reads.md), in
particular the shared Eq2 bit at each occurrence. All logs are binary.
Write \(M=6n,\ R=\log M,\ u=\lfloor\sqrt{R/64}\rfloor,\ r=2^u,\)
\(a=2u,\ L=2^a\). Work throughout one disc \(T=t+2Lz\) of
the [source deformation](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex),
\(i=v_2(t)<u,\ D=L/2^i\), at the prescribed precision \(P\).
The **same packing** will work for all discs. We use
\[
 W_*=\lfloor MD/R^{3/5}\rfloor,\qquad B_*=\lfloor M/R^{1/20}\rfloor .
\]
The results below are mathematical proofs and finite checks outside Lean.

## 1. Keep both ends inside one ordered pair of groups

**Lemma 1.** There is a deterministic polynomial time packing with
the following simultaneous properties for every simple cubic input.

* Padded size is \(M+o(M)\), and each side has padded load
  \((1+o(1))M/r\) per symbol per coordinate. At most
  \(n+O(M^{17/25})\) real rows can occur in packets with distinct
  coarse names at any one coordinate (the first section).
* Apart from \(O(M^{17/25})\) cut cycle edges, all links between
  groups belong to a perfect matching. There are \(O(M^{1/5})\)
  groups of \(O(M^{4/5})\) ports. For each ordered pair \(e=(g,h)\)
  the matching edges going from clauses in \(g\) to variables in \(h\)
  have **their own two families of packets**. All clause-side rows
  and their columns use the first family, all variable-side rows and
  their columns use the second. Both families access exactly the same
  list of physical bits, possibly through unrelated permutations
  and packet boundaries. No other packet uses these bits.
* The other packets are internal to groups apart from separate
  families for cut edges. As in [Theorem 7](near-reads.md), the
  internal cycle packets have a common coarse word at the two ends.
  So do all variable-side matching packets.

**Proof.** Take a perfect matching and its complementary cycles.
Split the cycles into pieces and bundle the pieces and small cycles
into elementary batches of \(O(M^{8/25})\) vertices as in near reads,
Lemma 5. At most \(O(M^{17/25})\) cycle edges are cut. Put occurrence
bits at their variables. Combine elementary batches greedily into
the stated larger groups. Separate matching edges that are internal
to an elementary batch. Split the remaining matching edges by their
ordered pair of larger groups (including equal groups). In each
class keep the clause and variable roles separate. Treat cut edges
by the same rules, in disjoint classes. Partition all other incidences
by larger group and role. There are \(O(M^{2/5})\) classes in total.

Use independent coarse words per elementary batch and independent fine
words per owner, splitting symbols after \(\lfloor u/2\rfloor\)
bits. Each class has uniform pair law on the full support or on the
support of pairs with equal coarse words. Both supports are invariant
under coordinate swaps and have uniform symbol marginals. For the sum
of the within-class squared deviations of full pair counts from their
means the expectation is \(O(M^{1+8/25})\). Indeed two terms with
disjoint seeds have zero covariance and each incidence can share a
seed with at most \(O(M^{8/25})\) others. Fix by conditional expectation
as in near reads. Pad each nonempty support to its class maximum
rounded up to a multiple of \(L\), then use the prescribed slot swaps.
By Cauchy-Schwarz across classes the excess is
\[
 O\left(r^{2a}(M^{2/5}L+M^{1/5}M^{33/50})\right)
   \le M^{369/400+o(1)}=o(M).
\]
Uniform padded symbol marginals follow class by class. Only clause
ports of the matching and of cut edges can enter the first section.
The edge partition was fixed before any seed was sampled. \(\square\)

The larger groups are used to sum the residual terms. For the
low-charge calculation we still use the coarse **symbols** at the
current coordinate. No compatibility of these two partitions of the
owners is required. The smaller elementary batches leave the slack
needed to pay for all ordered pairs.

## 2. A common parity set after the two physical reads

Take an off-diagonal matching class \(e\) of size \(m_e\).
Index the physical bits by \(y\). Write \(F,G\) for its two actual
\(m_e\)-square row kernels in the same physical column ordering, with
zeros outside each packet. In \(F\) one may mark the charge in the
first section by \(w\) as in [near reads, Section 8](near-reads.md).
Use the sum of minimum row and column difference indices on crossing
reads and zero on local reads. The matrix \(G\) needs no such mark.
All formulas hold coefficientwise with this mark.

Put \(\xi_y=2X_y-1\). For clause row \(s\) let \(D_s\) be the product
of its other two failure literals, \(b_s\) the forbidden bit and
\(\epsilon_s=2b_s-1\). For variable row \(j\) let \(a_j,b'_j\)
be its other two forms. Set
\[
\begin{array}{ll}
 A_s=2(1-(1-b_s)D_s)-\epsilon_s D_s\sum_y F_{sy},
 &B_s=-\epsilon_s D_s,\\
 C_j=2(1-a_j)(1-b'_j)+(a_j+b'_j-1)\sum_y G_{jy},
 &H_j=a_j+b'_j-1 .
\end{array}
\]
The doubled factors are exactly \(A_s+B_s(F\xi)_s\) and
\(C_j+H_j(G\xi)_j\). This uses the equality identity
\((1-a)(1-b)+(a+b-1)g\). The row sums in \(A,C\) are public
coefficients, including any marks. Cycle-cut bits may be fixed first.

For a set \(S\) of clause rows define the integral polynomial
\[
 Q_F(S,U)=\sum_{\substack{\phi:S\to[m_e]\\
          \{y:|\phi^{-1}(y)|\ \mathrm{odd}\}=U}}
                    \prod_{s\in S} F_{s,\phi(s)}.                 \tag{1}
\]
Use the analogous \(Q_G(J,U)\) at the variable end. Then the
**original sum** over this class of bits, multiplied by \(2^{m_e}\),
equals
\[
 \sum_{S,J,U}
 \left(\prod_{s\in S}B_s\prod_{s\notin S}A_s\right)
 Q_F(S,U)Q_G(J,U)
 \left(\prod_{j\in J}H_j\prod_{j\notin J}C_j\right).             \tag{2}
\]
Indeed the sum over signs kills each odd total multiplicity and
gives \(2^{m_e}\) for even multiplicities throughout. There are
\(2m_e\) doubled factors. No probabilistic assumption is made about
the two sets of reads. In particular
\[
 |U|\le\min(|S|,|J|),\qquad |S|\equiv |J|\equiv |U|\pmod2 .
\]
These tests apply packetwise on each shore with that packet's own
column subset. One can delete any two equal occurrences from a parity
test, keeping their full coefficient. A Boolean union cannot do this.

A filtered sum on the right need not be divisible by \(2^{m_e}\).
Keep **all** regions in the same scaled units. For \(m=\sum_e m_e\)
use precision \(P+m\), sum the scaled answers, then divide once by
\(2^m\). The low-charge branch can be computed at \(P\) and shifted
left by \(m\). The scale does not depend on any mask.

## 3. Choose the least expensive of three sets independently

For each class and each of the three masks allow a fixed reference,
and let \(d_e(X)\) be the distance to the corresponding reference.
Define
\[
 c_e(X)=\left\lceil\log\binom{m_e}{d_e(X)}\right\rceil,\qquad
 c=\sum_{e}\min\{c_e(S),c_e(J),c_e(U)\}.                       \tag{3}
\]
The minimum is taken **inside** the sum. Empty references suffice
to include all three near-complete as well as near-empty masks.
A fixed polynomial-size list of references per set with a canonical
nearest choice works as well.

**Theorem 2.** At time \(2^{O(M/R^{11/20})}\) and polynomial space
one can compute at all Taylor orders the following disjoint union
in the scaled units of (2).
\[
 \{C_{\rm first}<W_*\}
 \quad\cup\quad
 \{C_{\rm first}\ge W_*,\ c\le B_*\}.                          \tag{4}
\]
A constant times \(B_*\) works too. All internal cycle reads and
all physical bits are summed. In the second branch any two masks
on a class may be completely unrestricted if the third is cheap.
The global charge filter may also be removed in this branch.

**Proof.** The first branch uses [near reads, Theorem 6](near-reads.md)
or its first-prefix computation. Lemma 1 gives the required padded
loads. For the second, enumerate the physical bits of cut edges.
Both packet families on such edges now have known forms, including
their charge polynomials, since they use no other bits. There are
\(2^{O(M^{17/25})}\) choices. All diagonal classes and all other
internal packets can be processed inside their groups, retaining the
charge when appropriate.

Guess the three distances for each off-diagonal class, breaking ties
in (3) by a fixed order. If using lists, guess the reference indices
and check canonicity on the end that enumerates the mask. These guesses
cost \(O(M^{2/5}\log M)\) bits. For fixed guesses send a subset rank
of the winning mask relative to its reference. Reject out-of-range
strings. In (2) write \(L_S,R_J\) for the two parenthesized local
products. The two end calculations, at each fixed local assignment,
are respectively
\[
\begin{array}{c|cc}
 \text{sent}&g&h\\ \hline
 S& L_S & \sum_{J,U} Q_F(S,U)Q_G(J,U)R_J\\
 J& \sum_{S,U} L_S Q_F(S,U)Q_G(J,U)&R_J\\
 U& \sum_S L_S Q_F(S,U)&\sum_J Q_G(J,U)R_J .
\end{array}                                                   \tag{5}
\]
All summed indices obey their guessed tests. The two matrices in
(1) use only public data. Therefore either end can evaluate either
matrix even with the charge mark. Crucially, the test on each
uncommunicated mask is local after fixing the distances. Every triple
has one profile, one direction and one valid code. The same group can
send different types to different neighbours. The two directions of
one unordered pair can be treated separately.

Each group sums its physical assignment just once for the product of
all incident factors. This retains both directions of a cycle.
Streaming (1) by maps costs at most \(2^{O(m_e\log M)}\).
Degrees are polynomial, and ordinary polynomial products in \(w,z\)
suffice. Each group thus has entry cost \(2^{M^{4/5+o(1)}}\), with
polynomial space. Guessing one local degree of each mark and a digit
per group costs \(O(M^{1/5}\log M)\) bits. Total wire count is at
most \(B_*\), with degree \(O(M^{4/5})\) since each list length
is at most its class size. Apply the digit argument of
[hidden sum, Proposition 1](hidden-sum.md) at scale \(\Theta(B_*)\).
This costs exponent \(O(B_*/\sqrt{\log B_*})\), as claimed. \(\square\)

One can refine (3) to arbitrary blocks of matching edges by splitting
the packing classes **before** sampling, provided the total number
of classes keeps the padding estimate sublinear and the degree bound
holds. In particular, a further \(M^{1/10}\) subdivisions per pair
still give exponent \(1/16+1/4+33/50<1\) in the Cauchy-Schwarz
term. The choices of which mask to send may then differ on each block.

## 4. What survives after the common parity sum?

The usual symbol-based mode bound is \(O(N)\) bits for
\(N=M/\sqrt u\). The target using those symbol degrees is
\(O(M/R^{3/10})=o(N)\) bits. The larger allowance \(B_*\) in
(3) comes from the smaller degree of the polynomially many groups.
We test a particular strategy at the **first** scale, factoring the
matching matrix before applying the internal responses. Drop just
the two parenthesized local products of (2) and write
\[
 K(S,J;z,w)=\sum_U Q_F(S,U) Q_G(J,U),                         \tag{6}
\]
with products over ordered classes understood. All charges here refer
to this matching. Rank means minimum inner dimension over
\(\mathbb Z/2^P\mathbb Z\), equivalently the number of nonzero Smith
entries. Indeed an image factoring through \(k\) coordinates is a
quotient of a submodule of the corresponding free module, hence
generated by at most \(k\) elements by diagonal reduction. Reducing
the image modulo twice that image gives the reverse inequality.
Rank is subadditive.

**Lemma 3.** Let \(d\) be even, \(k=d/2,\ t=2d+1\).
For \(E_{ij}=1/(t+2i-2j)\), \(0\le i,j<d\), let \(Q\) be the
matrix (1) on all \(|S|=k\) and all parity sets \(U\). Then
\(Q Q^{\mathsf T}\) is nonsingular over the rationals and for
\(b=\binom dk\) and sufficiently large \(d\)
\[
            v_2\det(Q Q^{\mathsf T})\le24d^2 b .
\]

**Proof.** Restrict to \(|U|=k\). A map with \(k\) odd fibres is
injective, so this square matrix consists of permanents of submatrices.
Reverse the columns of \(E\), which only permutes parity sets. The
resulting matrix \(1/(3+2i+2j)\) is the positive definite Gram matrix
of \(x^{1+2i}\) on \([0,1]\). Compress its \(k\)-fold tensor power
to the orthonormal vectors obtained by summing all permutations of
distinct \(k\)-tuples and dividing by \(\sqrt{k!}\). Entries of
this compression are exactly the permanents, so it is positive
definite. Restoring every parity column preserves full row rank.
The Gram determinant is therefore positive, with all collisions included.

Let \(H\) be the lcm through the next power of two at least \(4d\).
Then \(\log H\le16d\) by the central-binomial induction of
[near reads, Theorem 8](near-reads.md). Each row of \(H^kQ\)
has integer entries with absolute sum at most \((dH)^k\).
The integer Gram determinant is at most \((dH)^{2kb}\) by the
Gram volume bound. Removing \(H^{2kb}\) only decreases its
valuation, proving the estimate. \(\square\)

**Theorem 4.** There are legally packed simple cubic inputs with
the group and role structure of Lemma 1, padded mass below \(3M\),
and an odd retained centre with the following property. For any
polynomial-size lists of references per ordered group pair in (3),
keep only triples with \(c>B_*\) and matching charge at least
\(W_*\) in (6). Sum out \(U\) and the entire charge tail.
At a single order within the prescribed jet the resulting matrix has
rank \(2^{\Omega(N)}\) at \(P\ge ML/u\). This holds with exactly
half the rows selected on each shore in each class, and contributing
parity sets at that order of sizes between \(m_e/2-o(m_e)\)
and \(m_e/2\).

**Packing.** Choose large \(u\), put \(q=r^a\),
\(g=2^{\lfloor(64u^2+2u)/5\rfloor}\), \(h=2^{62u^2}/g\),
\(d=2\lfloor L/(128\sqrt u)\rfloor\). Use \(g\) disjoint pairs
of groups. In each pair, in **each direction**, for every full
word \(A\) and each of \(h\) repetitions make two pairs of
matching packets.

* One clause packet and one variable packet both use the \(d\)
  even addresses \(0,2,\ldots,2d-2\) with identical ordering of
  the shared bits. The clause word is \(A\), the column and
  variable words are \(B\), obtained by flipping the first
  coarse bit at coordinate zero of \(A\). Unused odd positions
  swap this coordinate in the clause packet.
* A second pair is full, using \(A\) on all three owners and
  again identical ordering.

Thus \(p=2gqh,\ n=p(L+d),\ M=6n\) and
\(R=64u^2+2u+O(1)\) gives the prescribed \(u\). There are
\(\Theta(M^{1/5})\) groups of size \(\Theta(M^{4/5})\).
Each group has equal numbers of clauses and variables per word
since the flip is a permutation. Join them within each word and
group by disjoint four-cycles, using two clauses and two variables
per cycle. The third edge goes to a different group, so the input
is cubic and simple. Assign the cycle bits that same word. Pack
the remaining \(4n\) incidences within groups in full monochromatic
packets, possible by divisibility. Each cycle can be an elementary
batch, and there are no cuts. The padded mass is
\(4n+4pL<8n\), with uniform padded symbols by the permutation rule.
Only sparse clause packets can carry charge at coordinate zero.
All their real entries cross there.

**Coefficient.** Put \(t=2d+1\). In each sparse packet select any
\(k=d/2\) rows independently on each shore. Put
\(n_0=pd=\Theta(N)\). Each such row has zero constant since the
shift is odd, with derivative \(2L c_t E\) in \(z\), where
\(c_t=\mathcal C'(t)/\mathcal C'(0)\) is a 2-adic unit. The same
zero constant holds termwise in the charge mark since only even
positions through the real prefix enter the differences. At order
\(n_0=2pk\) all these rows must use their first derivatives and all
full-packet rows must use constants. This order lies below the odd
multiplicity \(u\lceil3M/u\rceil\).

In each class choose half of the full-packet rows on addresses
with \(x+t<L\), identically on the two shores. Those parity sets
are forced to be their translates by \(t\) with a unit scalar per
read. With \(f\) full slots in a class there are
\(2^{(1-o(1))f}\) choices by the binomial estimate since \(t/L=o(1)\).
On these slots distance below \(f/8\) or above \(7f/8\) from a given
reference excludes at most \(2^{H_2(1/8)f+o(f)}\) choices, where
\(H_2\) denotes binary entropy. This holds also for the translated
set by injectivity. Fix choices evading all three lists throughout
the submatrix. The sparse slots cannot undo either distance bound.
Thus every contributing triple has \(c=\Omega(M)>B_*\), irrespective
of its sparse parity sets. Their sizes have the claimed bounds.

Before subtracting low charges this submatrix is a unit times
\[
             (2Lc_t)^{n_0}(Q Q^{\mathsf T})^{\otimes p}.      \tag{7}
\]
Its average Smith valuation is at most
\(n_0(a+1)+24p d^2<P/4\) eventually by \(p\le M/(6L)\) and the
choice of \(d\). Hence at least \(3b^p/4\) factors survive.

**Subtracting all low charges.** In each sparse clause packet
use the two channels of [alternating reads, Corollary 9](alternating-reads.md)
with index weight \(j\) and total cost below \(W_*\). For fixed
signs each selected first derivative is a linear combination of
moments of the signs. On one channel send the row-mode multiplicities,
on the other the column-mode multiplicities. For each pair of lists
the selected-row coefficient depends on \(S\) alone and the other
factor can include all variable rows, signs and \(J\). Take the
sign average on the latter factor by extracting the empty parity set
modulo \(\xi_y^2=1\), which needs no division even for one list.
The full packets contribute a fixed unit. As in the cited estimate,
the log number of lists including zero modes and cost allocations is
\[
      O(p\log M+\sqrt{p W_*})=O(M/R^{3/10})=o(n_0).
\]
So this subtraction costs rank at most \(2^{o(n_0)}\). Subadditivity
and \(\log b^p=(1-o(1))n_0\) prove the theorem. \(\square\)

**Scope.** This tests factoring (6) across all clause versus all
variable responses for the stated class partition. The full packets
supply the distances and the sparse ones supply rank. Splitting those
two types before coding, or grouping the disjoint pairs together,
bypasses this test. In fact the example has a cheap scalar contraction.
We next use that distinction to improve the algorithm.

## 5. Choose a cut through the actual two packet partitions

There is a finer version of (5) with no assumption on the pairing
of the packets. For a class draw a source and sink (the clause and
variable groups), one vertex for each \(F\) packet and each \(G\)
packet, an edge from source to each \(F\) packet for its \(S\)
mask, and an edge from each \(G\) packet to sink for its \(J\) mask.
Join the two packet vertices sharing bit \(y\) by one wire for its
membership in \(U\). Merge parallel wires into a list. Every edge
here is undirected. The packet tensors are exactly (1). Use the
following costs.

* Each outside edge costs the subset code length relative to a
  prescribed reference on its list, using the actual distance.
* Inside, mark at most \(O(M/L^{1/2})\) lists over all classes for
  subset coding in advance, for instance every list of length at
  least \(L^{1/2}\). Other lists cost their raw lengths. This cap
  keeps the profile short even if the two partitions are transverse.

**Theorem 5.** In (4) the test on \(c\) can be replaced by
\[
                  \sum_e \operatorname{mincut}(e)\le B_* .      \tag{8}
\]
It can also include an extra option of coding all \(U\) in a class
at once as in (5), taking the cheaper option for each class. All
three class-wide options in (5) can be retained simultaneously.

**Proof.** Guess the distances for all subset-coded lists. There are
\(O(M/L+M/L^{1/2})\) such lists, costing
\(O((M/L^{1/2})\log M)=o(M/R^{11/20})\) profile bits.
Compute the cut deterministically, resolving equality by a fixed
rule. Even exhaustive search over packet placements fits this
profile budget. Represent each cut edge by its code and put the
packet tensors on their assigned sides. Enumerate uncut masks at
that side, checking their prescribed distances there. The cut
coordinates use the same decoded mask at both ends. Thus the
resulting product summed over cut codes is exactly the tensor
contraction for this profile. Packet masks and their maps can
all be enumerated within the entry budget of Theorem 2. No
profile is needed for raw edges. The incident bit count is at most
three times the number of matching edges touching a group.

For the class-wide \(U\) option take the cut placing all packets
on their own shores, use the class-wide code and check every
sublist on the decoded mask. For class-wide \(S,J\) there is a
minor issue with checking an aggregate \(U\) distance when packet
placements are mixed. Guess also, per \(F\) packet, the distance
to the restriction of the class-wide \(U\) reference. The \(F\)
vertex sees all those wires wherever placed, so their distances
are verifiable and sum to the class distance. Use the same device
for the \(S,J\) references at their original owners. With one
fixed global reference per mask per class this costs
\(O((M/L)\log M)\) additional bits. For a polynomial-size list
of arbitrary class references, checking nearest among them at
a mixed cut need not be local. The simultaneous version here
uses one fixed reference or a bounded number, or just the
empty set. Theorem 2 itself has no such restriction. \(\square\)

**A mixed example.** With empty references take three disjoint
pairs of equal-length packets in a class. On the first take
\(S\) full and \(J,U\) the same half set. On the second
take \(J\) full and \(S,U\) the same half set. On the third
take both shores half full and \(U=\varnothing\). Now each class
mask has size \(2d\) out of \(3d\) for the two shores and \(d\)
out of \(3d\) for parity. All class-wide costs are linear, yet
(8) costs zero by sending respectively \(S,J,U\). For \(4\mid d\)
these tensors are nonzero over the rationals on positive kernels
since one can realize the parity by using the requested columns
once then filling the excess by pairs. For instance take even
slots and the common no-hit derivative in Lemma 3. This example
distinguishes the coding tests independently of the charge filter.

**A stronger stress test for (8).** In Theorem 4 use empty references.
Require \(L/2\) selected rows **in each full packet**, all chosen
from \(0\le x<L-t\). Allow these choices to vary independently
on the two shores. At order \(n_0\), the common parity forces
the choices to agree in every full packet. Every surviving choice
has a cut cost of at least \(\lceil\log\binom L{L/2}\rceil\)
per full pair, since each such pair forms its own three-edge path.
This bound holds even for raw inner wires. All three class-wide
options also cost \(\Omega(M)\) in total by the same size estimates.
The low-charge subtraction on the sparse factors is identical for
each diagonal choice. The resulting residual matrix on this larger
restriction is a direct sum of
\[
                      \binom{L-t}{L/2}^{p}
\]
unit multiples of the same sparse residual submatrix. Hence its
rank across the two shores is \(2^{\Omega(M)}\), even after (8).
This statement uses the **group** split. The full-packet equality
is local in the original symbol split. There is no inference from
this rank to the time for the final scalar.

The next useful freedom is therefore to move the internal responses
along with the locally forced equalities, or to exploit how those
responses weigh different diagonal choices. A calculation that
only factors the matching matrix against two independent response
tables pays for the entire diagonal.

## 6. A scalar test after optimizing the group partition

**Corollary 6.** For each guessed profile in Theorem 5 minimize the
total cost also over mergers of the large groups into parts of port
load at most \(M^{17/20}\). An internal class costs zero. This enlarged
region has the same running time. Enumerating partitions takes
\(2^{O(M^{1/5}\log M)}\) time and a canonical tie rule suffices.
Internalize every mask test of an internal class and keep the same
scaling. Maximum degree and entry exponent are now \(M^{17/20+o(1)}\),
still within the bounds. This handles the entire scalar of Theorem 4.

**Theorem 7.** With empty references, there are simple cubic inputs
on which even the sum omitted by Corollary 6, after imposing charge
at least \(W_*\), has a nonzero Taylor coefficient after all internal
responses and physical assignments are summed, modulo \(2^{P+n}\)
in the scaled units. The packing has the three source guarantees.
The result applies to the displayed partition and its mergers.

**Construction.** Use the parameters of Theorem 4, replacing the
\(g\) independent pairs by two shores of \(g\) groups with both
directions between every opposite pair. Use \(h/g\) repetitions
per word per direction per pair, still divisible by \(L\). Counts
per group and all matching packets are unchanged in aggregate.
Keep the four-cycles but pack their incidences on the even slots
only, doubling their padded mass to \(8n\). Total padded mass is
below \(12n=2M\), with uniform symbol loads. Every cycle form has
zero constant at \(t=2d+1\). One may construct only the matching
as inter-group wiring, with no cycle cut. Use the matching as
the designated perfect matching throughout.

Let \(s\) be the minimum number of sparse clause rows whose
capacities \(j=x/2\) sum to at least \(W_*\). Such rows exist since
\(p d(d-1)/2=\Theta(ML/u)\) exceeds \(W_*\) eventually. In fact
\(s=O(W_*/d+1)=o(M)\) by using the upper half of those capacities.
Only those packets can carry charge. Thus at order \(s\) in the
tail every contributing term uses exactly \(s\) sparse clause reads,
each at its derivative, and no further positive order. This includes
reads in the constant-in-sign part \(A\). All internal forms and
sparse variable forms are zero at the centre. The variable factors
in doubled units therefore reduce to \(2-(G{\bf1})_j-(G\xi)_j\).
The two internal forbidden bits at every clause are set to zero,
so \(D=1\) at this order. Forbid one on the external sparse rows.

**An exact linear combination of signings.** Only for this proof
vary the external forbidden bits of the full packets. In every full
packet choose \(L/2\) hit rows \(x<L-t\) as a set \(Z\). Let
\(c=c_t\) be the unit at a hit. The two doubled clause factors
there for forbidden bits zero and one are
\[
               c+c\xi_{x+t},\qquad 2-c-c\xi_{x+t}.
\]
On \(Z\) take weights \(2-c,-c\) on these alternatives, obtaining
\(2c\xi_{x+t}\). Elsewhere take weights \(1,1\), obtaining \(2\),
also at misses. These identities hold separately in the constant
and sign channels. All mask, charge and merger tests are independent
of the signing. Hence the same tensor product of weights is legitimate
**after filtering**. The weights are 2-adically integral.

Identification of parity now forces exactly \(Z\) on both shores and
\(Z+t\) in the middle of each full pair. Each inter-part class
costs \(\Omega(m_e)\) by the three-edge paths of Section 5 and the
class-wide estimates. Each part contains at most
\(O(M^{17/20-4/5})=o(g)\) groups. By uniform complete bipartite
traffic only \(o(M)\) matching edges can be internal under any
such merger. Hence the cost exceeds \(B_*\) for **every**
remaining term. For a full pair the scaled factor including the
variable responses is exactly
\[
       2^L(-c^2)^{L/2}(2-c)^{L/2-t}2^t ,
\]
of valuation \(L+t\) because \(c,2-c\) are units.

**Noncancellation.** On sparse packets the variable side forces
empty parity. The sign average restores the original \(0,1\) inputs
to the \(s\) selected clause forms. In scaled units their combined
contribution is
\[
  2^{pd}(-1)^s (2Lc_t/H)^s
   \sum_{X\in\{0,1\}^{pd}}\ \sum_{|I|=s}
       [w^{\ge W_*}]\prod_{x\in I} (E_H(w)X)_x .              \tag{9}
\]
Here the bracket sums coefficients, \(H\) is as in Lemma 3 and
\(E_H\) is block diagonal with blocks \(HE\) marked by the two
difference indices as in (9) of [alternating reads](alternating-reads.md),
charging their minimum. The prefactor accounts for doubling both
shores and averaging signs. The sign argument of [near reads,
Theorem 8](near-reads.md) applies directly. In detail the column
difference of order \(b\) is a positive multiple of the integral
of \(y^j y^{-b}(1-y)^b\) against a positive measure on \(0<y<1\)
(use \(y=x^2\) in the integral for the reciprocal). The row
difference of order \(a\) replaces \(y^j\) with \((y-1)^a\).
For exact minimum \(m\), column orders above \(m\) use row order
\(m\), and order \(m\) uses the row binomial tail starting there.
For minimum at least \(m\) every allowed column order uses that
tail. Taylor's integral remainder gives sign \((-1)^m\) throughout.
At the first row reaching the budget use the tail for its deficit,
with exact preceding charges and unrestricted positive later forms.
The resulting weak sign is \((-1)^{W_*}\), strict for a capacity
maximizing set and the all-ones input by filling capacities in order.
All denominators are positive since \(t>2(d-1)\).

The integer sum in (9) has log absolute value at most
\(2pd+s\log(dH3^{2d})\) by bounding each difference by
\(2^{a+b}H\) and summing both binomial factors. Adding the
prefactors, all \(2n\) free cycle-bit sums and the full-packet
valuation costs at most \(O(M+s(d+a))=O(M+W_*)=o(P)\).
So the linear combination is nonzero at working precision. At least
one actual signing has the asserted nonzero omitted sum. This is
a statement about a Taylor coefficient on one disc. \(\square\)

## 7. Recover that coefficient without sending the diagonal

**Proposition 8.** In this packing the complete first-section
tail through order \(s+\lfloor B_*/\log R\rfloor\) fits the target
time, for **every signing**. In particular it includes the coefficient
in Theorem 7, with no enumeration of the sign combination.

For this computation use the entire high-charge branch afresh.
Expand the two internal cycle forms at each owner. Only a total
of \(j\le\lfloor B_*/\log R\rfloor\) such forms can occur in the
indicated orders, since each has zero constant and the charge
already needs at least \(s\) other reads. Keep the remaining
affine function of the matching form at the owner, with the chosen
cycle subset specified. Place those functions and **both** matching
packet families at the ordered class. This is possible since every
owner has exactly one matching edge. The class sums its common bits
directly at full precision, with no restriction on the matching
choices. The original group retains all the cycle bits and inserts
the selected cycle forms. Communicate only the selected cycle rows
using size and subset rank per direction on each class. The total
length is \(O(M^{2/5}+j\log(2+M/j))=O(B_*)\). The ordered classes
can be bundled into \(O(M^{1/5})\) extra groups of size \(O(M^{4/5})\).
The proof of Theorem 2 applies. Together with the low-charge
branch this computes the full stated jet. Use this replacement
throughout the indicated orders to avoid overlaps.

This argument also works at every order with a bound on the number
of selected internal cycle forms in place of the order bound, on
any packing of Lemma 1 (handling cut edges explicitly). The genuinely
unresolved case has many internal responses as well as expensive
matching cuts. The test of Theorem 7 explains why a rule discarding
everything above the communication threshold would give a wrong
coefficient even on an instance admitting a different short calculation.

## 8. A single adaptive sum including internal responses

**Theorem 9.** Enlarge the graph of Section 5 by inserting one new
vertex per outside packet edge, between the owner group and the
packet. Leave the previous \(S\) or \(J\) edge between that vertex
and the packet. Join the owner group to the new vertex by the list
of the two cycle positions per owner in the packet. Its mask is the
subset of cycle forms used after expanding the local polynomial.
Allow the same distance codes on these new edges. Use the minimum
of the old and enlarged cut costs per class, followed by Corollary 6.
The sum of all accepted profiles at every Taylor order has the same
time and space bounds. In particular this covers the recovery in
Proposition 8 without changing algorithms at any Taylor order.

**Proof.** At the new vertex put the coefficient of the chosen
cycle monomial in \(A_s,B_s\) or \(C_j,H_j\), as dictated by its
matching mask bit. Multiply such coefficients over the owners.
For this extraction use a distinct formal variable for each cycle
row form before substituting its value. These polynomials are
multiaffine in the two variables. This retains even the terms in
\(A_s,C_j\) involving a marked matching row sum. At the original
group put the product of the selected cycle forms on the same
assignment to its actual cycle bits. Cut cycle forms can first be
evaluated on the separately guessed cut bits. Any owner not involved
in an off-diagonal matching class stays local. This is an identity
of polynomials before any assignment sum.

Add the distances of the new lists to the profile. An original
placement can always be reproduced by keeping the new vertices
with the corresponding group. A class-wide code is still available
as a separate option. To implement this option retain the new
vertices at the original groups and enforce their cycle distances
there, including when summing over \(S\) or \(J\) locally.
In the enlarged graph per-packet checks for global \(S,J\) distances
can be made at the adjacent packet vertices. Charge, distances,
partitions and placement rules now select one representation
per term. An internal edge is summed exactly once, and a crossing
edge uses the same code on both sides. The number of vertices
added is \(O(M/L)\), the raw number of list positions per group
increases by at most a constant factor. All previous bounds hold.

With empty references place both packet families and all new
vertices of each class on the same side. Then only cycle positions
need cross. The total code length is bounded by
\(O(M/L)+\log\binom{2n}{j}\) for \(j\) used positions in the
off-diagonal classes, by multiplying the binomial counts. For the
range in Proposition 8 this is below \(B_*\) eventually. In general
one can move only some packet responses and leave the others at
their owners. This costs the sum of the boundary lists of that
particular cut, without paying for every internal choice. \(\square\)

**Remaining case.** It would suffice to compute the scaled sum
when the charge reaches \(W_*\) and *every* permitted merger and
response placement has cost above \(B_*\). Theorem 7 is a
counterexample to omitting the tail with the earlier interface.
It is covered at its first nonzero order by Theorem 9. No bound
on the whole new residual sum has been proved.

## 9. Reproduction

Run `python -B experiments/paired_requests.py` from the research root.
The [script](../experiments/paired_requests.py) writes
[results and source hashes](../results/paired_requests.json).

* Three four-clause fixtures each check 4,096 physical assignments
  against (2) and 144 profile comparisons using (5) modulo \(2^{112}\).
  Removing all terms with repeated columns on either side changes
  all three scaled totals. These are numerical evaluations at \(z=1\).
* Transverse partitions of six shared bits yield 8,172 nonzero
  terms and 215 profiles. Each deterministic cut is contracted
  independently on its two shores. The three-path example has
  class-wide costs \(9,9,9\) and mixed cost zero, excluding the
  fixed profile description.
* The integer matrices for \(d=4,6,8\) use scale \(\mathrm{lcm}(1,\ldots,L)\)
  per derivative instead of \(2Lc_t\). The unfiltered Gram matrices
  agree entrywise with direct sign sums. At threshold \(d\) the
  ranks modulo \(2^{512}\) are \(2,16,68\) out of \(6,20,70\).
  The recorded valuation correction is for the entire matrix entry.
* The full-packet isolation check uses \(L=8,t=3\) and a local code
  cutoff of six. Of 256 signings, 32 give a nonzero filtered sum.
  The weighted result has valuation 11. A two-row even-slot packet
  checks the stripped first derivative at threshold one separately.
  These are small identities, not the growing parameters of Theorem 7.
* For a five-edge path with two matching rows, arbitrary fixed
  internal values and two different packet placements, the script
  extracts cycle coefficients by Boolean inversion. Direct evaluation
  agrees with the scaled sum. All five cuts agree on each of 89
  nonzero-support profiles, giving 445 comparisons.
