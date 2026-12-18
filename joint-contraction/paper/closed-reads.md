# Closing one matching read can create an exact cancellation between full-rank tables

The main construction here uses [the six-variable site](ring-response.md).
The two-site test sums an actual matching bit while composing the
stationary matrices. Its two constituent tables each have rank four
in the open transfer test, for which the previous maximum was three
among triangularizable sites. The argument uses a different
partition into stationary and deformed edges from the one-site
experiment. [Open ports](open-ports.md) proves an obstruction on
locally sparse graphs for arbitrary literal signs.

## 1. Keeping both interfaces until the actual sum

At a site let \(y,x\) be the incoming and outgoing stationary
bits, \(z\) the exported bit and \(a\) the physical input of the
matching row. Use the same wiring and forbidden words
\((0,b_j,c_j)\) as in [ring responses, Section 1](ring-response.md)
with varying \(b,c\), little-endian, \(c_2=0\). Write \(V\)
for the four by four matrix whose row \(2z+d\), column \(2y+x\)
counts the internal assignments after omitting matching clause 2
and imposing \(d=[u_2=0,u_3=b_2]\). The true response is
\[
             K(a,z;y,x)=V_{2z,2y+x}+aV_{2z+1,2y+x}.             \tag{1}
\]
The change from the two demand coefficients to input values at
zero and one is unimodular. In particular rank four of \(V\)
means that all matrix entries are spanned over the rationals.
If several such sites are composed along the ring alone, their
other ports independent, all four entries are still spanned:
in the span take identity at every site except one. No invertible
end changes can make every response triangular.

Instead let the **next** site read this site's exported bit.
With index order \(00,01,10,11\) form
\[
                P_{(a,y),(z,x)}=K(a,z;y,x).
\]
Two-site composition is ordinary multiplication of the \(P\)'s.
The inner indices sum the actual exported variable and the
stationary bit simultaneously. A string of such sites has one
external read at the first site and one export from the last.
This is still a simple cubic network: every internal export is
used by exactly the next site, and arbitrary external bijections
of string ends complete the matching. Each open response extends
affinely from \(a=0,1\) to the deformed read \(f\), by evaluating
\(K(0)+f(K(1)-K(0))\).

Let \(D\) have rows \((1,-1,0,0),(0,0,1,-1)\) and \(C\) have
columns \((1,1,0,0)^t,(0,0,1,1)^t\). In the stationary basis
with columns \((1,1)^t,(1,0)^t\), the lower-left entries of
the four responses are the matrix \(DPC\). This is a linear
test on the product, not on its factors.

**Theorem 1.** There are 13 choices of start, 15 choices at each
interior site, and ten choices of end given below, all individually
full-rank over the rationals, for which every such string of
length at least two passes \(DPC=0\). The second diagonal is
a unit sign times \([z=0]\), independent of \(a\). These choices
can be made independently at every string and every position.

**Proof.** Use \(h=(0,-2,1,1)\). In the finite catalogue use
the tests
\[
       DP_L=\pm\binom11 h,\qquad hP_B=\pm h,\qquad
       hP_R=\pm(1,-1,0,0).                                     \tag{2}
\]
The sign on each right side is common to the whole equality.
The conditions prove the assertion by multiplication, since
\((1,-1,0,0)C=0\) and the first column in each two-column
block reads out the second diagonal after changing basis.
The complete choices are the lists start_labels, middle_labels
and end_labels in the [certificate](../results/closed_reads.json).
For a direct, unbounded-length example choose
\[
 (b,c)_L=(61,25),\quad(b,c)_B=(7,51),\quad(b,c)_R=(0,49).
\]
Their open determinants are \(-4,-112,8\), respectively. In
the new order their transfers are
\[
 P_L=\begin{pmatrix}7&2&6&6\\7&4&5&5\\10&4&8&8\\10&6&7&7\end{pmatrix},
 \quad P_B=\begin{pmatrix}1&2&3&3\\3&8&10&10\\2&4&7&7\\4&10&14&14\end{pmatrix},
 \quad P_R=\begin{pmatrix}1&4&6&6\\4&8&11&11\\2&6&8&8\\5&11&14&14\end{pmatrix}.
\]
Direct multiplication gives signs \(+,+,-\) in (2).
This also supplies an example independent of catalogue enumeration.
\(\square\)

At length two the contributions to \(DP_LP_RC\) **before**
summing the middle export, in the order zero and one, are
\[
 \begin{pmatrix}-24&-44\\-24&-44\end{pmatrix},\qquad
 \begin{pmatrix}24&44\\24&44\end{pmatrix}.
\]
The two answers are individually nonzero. The entries after the
full sum in the transformed stationary basis, now indexed by
\((a,z)=00,01,10,11\), are
\[
 \begin{pmatrix}
 203&58&0&-1\\392&196&0&0\\290&83&0&-1\\560&280&0&0
 \end{pmatrix}.                                                 \tag{3}
\]
The first diagonal is \((7+3a)(29+27z)\). A ring of \(q\) of
these pairs and any external matching has count \(763^q+(-1)^q\)
by the same argument as [ring responses, (3)](ring-response.md).
Indeed \(7\cdot29+10\cdot56=763\). With multiple rings the
edge interaction on the two phases is
\(\left(\begin{smallmatrix}763&7\\-85&-1\end{smallmatrix}\right)\),
of determinant \(-168\). Arbitrary shared packet reads are allowed
in (3), with one common physical assignment per packet.

**Exact finite comparison.** Test all \(2048^2\) ordered pairs
in each direction, in the displayed basis. With the next site
reading the preceding one, 1,406 pairs are triangular. Exactly
130 have both constituents full-rank, precisely the Cartesian
product of the start and end lists. Ten of those split both
diagonals into products in \(a,z\). With the preceding site reading
the next one, the transfer has rows \((z,y)\), columns \((a,x)\).
There are 1,946 triangular pairs, none with both constituents
full-rank. These are finite counts for this geometry. They use
the physical input values on both axes, not the demand coefficients.

## 2. Arbitrary signs within the reduced algorithm

Suppose a ring is divided into strings with a backwards matching
along each string as above. Individual strings may be arbitrary
or satisfy (2). At the counting point and for a given external
matching \(\rho\), precompute the four responses of each string
by four by four products. Each string is one site of the
[previous ring algorithm](ring-response.md). This is true for
arbitrary string lengths, with polynomial bit growth by the
original assignment sum. At fixed ring state indices the entire
remaining sum follows the cycles of \(\rho\) with two by two
entries in \(z_i,z_{\rho i}\). Each of the two diagonals may
depend jointly on both variables.

With \(q\) strings, \(h_0\) rings without any failed tests and
\(k\) strings failing the triangular test, the counting exponent is
\[
 O\left(\log M+h_0+k\log(2+q/k)\right).
\]
This follows by the nondecreasing run argument of Theorem 2
there. When \(q=\Theta(M)\), the deterministic packet choice of
Theorem 2b there adds \(O(\sqrt q)\) in the exponent to compute
the deformed scalar at full polynomial precision. It deforms
only the \(q\) remaining matching edges, with no deformations on
inner reads in (2). For fewer strings one can use the same
packing with its parameters measured against the reduced size,
or solve the counting problem directly. Nothing requires separate
deformation parameters at different sites.

There is also a recognition algorithm for fixed \(\tau,\pi\)
on the original six-variable sites. Along each ring list all
intervals for which the next site reads the current one at every
internal step. Their matrix products can be built successively.
Test \(DPC=0\) on each, including singletons. Find a tiling
minimizing the number of failures by trying every cut of the
ring and using shortest paths in the acyclic graph of prefix
lengths with those interval costs zero or one. Every tiling is
considered and singletons always suffice. Per-ring alternatives
can also be retained by number of strings and number of failures
by ordinary dynamic programming. The remaining matching really
is a bijection: its unmatched domains are exactly the first
sites and its unused images exactly the last sites.

## 3. What changes for distant reads

If two full-rank sites are separated by a segment with independent
ports, summing a long matching shortcut between them need not
give the two-site cancellation. The following local test handles
a single such shortcut. Let \(A,B\) be full-rank tables of the
six-site catalogue, with \(B\) reading the export of \(A\).
Let \(X\) range over the span of two by two stationary
responses, i.e. \(X\in\mathrm{Mat}_2(\mathbb Q)\),
from the intervening segment. If this span is full, every
\(X\) is allowed by linearity. For left and right terminal
lines use a nonzero row \(u\) and a nonzero column \(v\).
A necessary and sufficient condition for their projected entry
to vanish identically is
\[
 \sum_{j=0}^1 u A(a,j) X B(j,z)v=0\qquad\text{for all }a,z,X.     \tag{4}
\]
Stack the two-component rows \(uA(a,j)\) by \((a,\text{component})\)
with columns \(j\), obtaining \(E\). Stack \(B(j,z)v\) by
\((z,\text{component})\) with rows \(j\), obtaining \(F\).
Testing the four elementary matrices in (4) is exactly \(EF=0\).
Full rank of each original open table ensures neither matrix
is zero. Consequently both would have to be rank one with
orthogonal middle lines. This is much more restrictive than
the single scalar test for the empty intervening segment.

**Proposition.** For this six-variable site, (4) is impossible
whenever \(V_A,V_B\) have rank four. This applies to every
choice of the end lines. Indeed the other rearrangement of
\(K_A\), with row \((j,y)\) and column \((a,x)\), is invertible.
Its determinant equals \(\det V_A\) for every one of the 2048
tables. One can verify the equality by the integer enumeration
below. Thus the rows \(u A(a,j)\), concatenated over \(a\)
separately for each \(j\), are independent: they are combinations
of disjoint pairs of rows of an invertible matrix. Hence
\(\operatorname{rank} E=2\). This proves the assertion.

In fact this argument allows any number of **interior** matching
edges already closed, provided the remaining segment still spans
the four matrix entries and its exposed ports vary independently.
[Open ports, Theorem 1](open-ports.md) gives a sufficient test
directly on the original incidence graph for such a span. For
the particular pair (3) one can insert sites of type \(B\) in
(2) by closing a chain of consecutive matching reads. Inserting
even one independently exposed full-rank site between the two
endpoints while retaining just the direct shortcut loses the
triangularization in every basis. The distinction concerns which
actual bits are summed together.

### Bundles of arbitrarily many long reads

**Theorem 2.** Consider a sequence of \(k\) exporting sites, an
independent segment spanning all two by two stationary matrices,
and \(k\) reading sites in that order. All \(2k\) sites have
full open rank in the catalogue. Connect the reads to the exports
by **any** permutation. Leave the exporters' own reads, the
readers' own exports, and the other ports of the middle segment
independent. The resulting response still spans all two by two
matrices over the rationals, even after summing all \(k\) shared
bits simultaneously.

**Proof.** Let \(H\) be an arbitrary two by two matrix annihilating
every resulting response under the entrywise pairing. Insert
each elementary matrix at the middle by linear combination.
This frees the right stationary index of the last exporter and
the left index of the first reader as independent tests. Together
with the last exporter's external read we now have all four
columns \((a,x)\) of its invertible rearrangement in the previous
proposition. Apply the inverse to these four zero equations.
The result fixes its exported bit arbitrarily at the corresponding
reader and exposes the stationary index one step earlier.
Repeat all the way to the left. Thus for each left terminal index,
the corresponding row of \(H\) annihilates every row of every
reader product, with **all** of their matching inputs and exports
now freely specifiable. Those products span all two by two
matrices since each factor does. Hence \(H=0\). The induction
never used the ordering of the matched heads. \(\square\)

**Proposition 3 (readers first).** Exchange the two groups in
Theorem 2, so the readers precede the independent segment and
the exporters follow it. Label readers in their order on the
path. Let \(P_*\) be the transfer of the exporter supplying
reader 1. The dimension of the response span is at least
\(\operatorname{rank} P_*\), which is three for 1586 full
sites and two for the remaining 16. If that exporter is
not the last exporter and has rank three, the full dimension
four holds under the additional test below.

**Proof.** For each full-rank site in the catalogue the following
properties hold, writing \(A_a=K(a,0)\), \(B_a=K(a,1)\).

1. \(B_a=p_a{\bf1}^t\) for a strictly positive column \(p_a\),
   and \(p_0,p_1\) are independent.
2. For each rational \(t\ge0\), at least one of
   \(A_0+tB_0,A_1+tB_1\) is invertible.

Here is the finite certificate for these assertions. The first
test compares the two columns, their signs and a two by two
determinant for each table. For the second form the two vectors
\(d_a=\det A_a,\ e_a=\det(A_a+B_a)-d_a\). The determinants at
\(t\) are \(d_a+t e_a\) by property 1. In 1542 cases \(d,e\)
are independent. In the remaining 60 cases \(d\ne0\) and
\(d_ae_a\ge0\) for both coordinates. The
[checker](../experiments/closed_reads.py) performs all comparisons
on integers. In particular the assertion covers arbitrary
nonnegative weights without discretization.

Fix **the readers' own exports** to one. This is a restriction
on independent external ports. Write \(w_i\) for the bit supplied
to reader \(i\) by its matching exporter. The reader product is
\[
 p^{(1)}_{w_1}\left(\prod_{i=2}^k{\bf1}^t p^{(i)}_{w_i}\right)
 {\bf1}^t .
\]
In the sum over matching bits every factor in parentheses is a
strictly positive unary weight. Hence at each corresponding
exporter its matrix becomes a positive multiple of
\(A_a+tB_a\) for a positive ratio \(t\). Choose the free input
of each such exporter by property 2, making all these matrices
invertible. Leave the input \(a\) of the exporter supplying
reader 1 free. The products of the chosen matrices before and
after this exporter are fixed invertible matrices \(U,V\)
(including the positive weights). The resulting responses are
\[
          \sum_{w=0,1}p^{(1)}_w{\bf1}^t X U K_*(a,w) V .
\]
By property 1 change the left basis to the two columns \(p^{(1)}_w\)
and remove the invertible \(V\) on the right. The row
\({\bf1}^t XU\) is arbitrary. The span is the row span of
\(K_*(a,w;y,x)\) in the split \((a,y)|(w,x)\), exactly \(P_*\).
This proves the bound using only the restricted responses.

When \(P_*\) has rank three, its kernel is generated by
\((0,0,1,-1)^t\) by property 1. The restricted response space
in the changed left basis consists exactly of all matrices
with second row proportional to \({\bf1}^t V\). If varying a
free input after this exporter gives another invertible product
\(V'\) with \({\bf1}^t V'\) nonparallel to \({\bf1}^t V\),
two distinct hyperplanes together span dimension four. This is
the additional test. It suffices to vary just the next exporter,
retaining the later invertible factors.

There is a second test when this exporter is last and has rank
three. The only possible annihilator is the rank-one test with
left covector \(u\) killing \(p^{(1)}_0\) and right column
\(v=(1,-1)^t\), since now \(V=I\). Free the export of reader 1
by setting it to zero. Terms with \(w_1=1\) still vanish on the
right. At \(w_1=0\) the row \(u A^{(1)}_0\) is nonzero because
the two rows of the first input-zero slice of \(P_1\) are
independent (verified for all full sites). At the last exporter
choose \(a\) with \(A_a\) invertible. If \(k=1\), arbitrary
\(X\) now gives a nonzero pairing. If \(k>1\), keeping all
other reader exports one, replace the unary weights on the
exporter supplying reader 2 by
\(\lambda_j=u A^{(1)}_0 p^{(2)}_j\).
They are not both zero. Whenever
\(\lambda_0 A_a+\lambda_1 B_a\) there is invertible for some
input \(a\), every intermediate exporter can again be made
invertible. The reader product after projection is now a
scalar times \({\bf1}^t\), with the scalar absorbed into the
weights. Choosing \(X\) gives a nonzero pairing as required.
This additional test suffices for dimension four. In particular
it works for nonzero \(\lambda_0\) at all 1542 independent
sites, even for negative ratios. \(\square\)

**Corollary 4.** For a single shortcut across an independent
full-span segment either orientation preserves all four dimensions
on the whole full-rank catalogue. For the remaining 16 exporters
in the readers-first case, form a matrix with rows indexed in
lexicographic binary order by \((l,a,x,r)\) and columns by
\((y,s)\), with entry
\[
          \sum_w K_{\rm read}(w,l;y,x) K_{\rm export}(a,w;r,s).
\]
This uses the elementary matrix at the middle with index \(x,r\).
For 24,768 of the \(16\cdot1602\) ordered instances rows
\(0,1,2,3\) have nonzero determinant. For the remaining 864
rows \(0,1,2,8\) do. The checker uses integer determinants and
also checks the first four rows directly from the original axis
order. [Reverse reads](reverse-reads.md) now proves the full span
for any number of shortcuts in this order. [Long reads](long-reads.md)
gives two constructions with a constrained middle and a faster
packet trace after contraction.

The argument gives a more general elimination test. View the
paired endpoints as a tensor network whose boundary includes
all independently tested bits. Whenever both \((a,x)\) ports
or both \((z,y)\) ports of a full site are available, move the
boundary through it by the invertible rearrangement, exposing the
other two ports. The same applies to the split \((a,z)|(y,x)\).
If a wire has already become free at both ends it contributes a
nonzero identity tensor. If the test reaches the two terminals
as separately free legs, no annihilator survives. This test uses
only which ports are available and can handle several intervening
segments. The missing third split \((a,y)|(z,x)\) is exactly
the transfer in (2), whose singularity makes the positive
construction possible. The inverses in this paragraph and in
Theorem 2 are over the rationals. The displayed open determinants
can be even, so this argument does not give the integral right
inverse of [open ports](open-ports.md).

## 4. Checks

Run the Python and NumPy [checker](../experiments/closed_reads.py)
from the research root. It enumerates all signs by the private
truth table, compares signed integer determinants by 24 permutations,
and tests both directions of all ordered pairs using integer matrix
products. Private counts are at most 16 and the input-value
tables are bounded by 32. Even \(24\cdot32^4\) and products of
two entries of a transformed pair, bounded by
\((4\cdot4\cdot32^2)^2\), fit in signed 64-bit arithmetic.
The shortcut minors are bounded by \(24(2\cdot32^2)^4<2^{63}\).
Both orders of 33 permutations through four long reads are also
tested directly, with fixed endpoint types and a full middle site.
Long products and the direct sum use arbitrary-precision integers.
The 122-site check uses eight repetitions of all 15 middle choices.
Eight comparisons modulo \(2^{112}\) use the full exported-bit
trace and the collapsed calculation on the same physical network,
including shared dense reads and crossing packets. The open-port
path and square checks test the integral unit minors for all
16 sign choices each. These are mathematical arguments and
finite checks outside the Lean library.
