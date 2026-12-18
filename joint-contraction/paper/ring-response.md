# Exact ring sums with exported variables and shared Cauchy reads

We use the scalar question of [cycle pins](cycle-pins.md). Two features
matter together. The bit exported by a site must stay available to the
other sites. The two diagonal entries after a change of basis must
separate that bit from the row reading the other sites. Triangularizing
after fixing only the reads can fail, as in
[exterior completion, (7)](exterior-completion.md).
Here we meet both tests in an actual family. We also give a separate
[reduction for one reference switch](one-switch.md).

## 1. A cubic construction

Use two permutations \(\tau,\pi\) of \(m\) sites. Each site has six
variables and six clauses. Thus \(n=6m\) and \(M=36m\) in the previous
port convention. Inside site \(i\), abbreviate the six bits to
\(u_0,\ldots,u_5\), put \(y_i=u_0,\ z_i=u_5\), and let \(u_6=y_{\tau i}\).
Clause \(j\) has inputs \(u_j,u_{j+1},u_{p_j}\) with
\[
  p=(2,4,5,0,3,1),\qquad b=(0,0,1,1,0,0),\qquad c=(1,0,0,1,1,1).
\]
Its forbidden word is \((0,b_j,c_j)\). Only at \(j=2\) replace
the third input by \(z_{\pi i}\). All three inputs are distinct, even
for fixed points. Each variable appears once in each role since the
second and third roles are permutations. The four purely internal
clauses already connect all six variables.

Keep those internal wires and the ring wires stationary. Deform **only**
the \(m\) occurrences at \(j=2\), replacing the third input by \(f_i\).
For a packet with row set \(I\) and column set \(J\) this means
\(f_i=\sum_{j\in J}W_{ij}(T)z_j\), with the matching as its bijection
at zero. Real row sets partition the sites, as do real column sets.
Holes can be suppressed. We allow different row and column sets in
each packet. Every identity below holds for arbitrary functions
\(f_i(z)\) over a commutative ring up to the packet evaluation step.
Only there do we need row locality. No other occurrence of the four
private bits per site is deformed. This is a new choice of polynomial
before interpolation, of degree at most \(m(2L-1)\) in the Cauchy
case. The statements on discs refer to this polynomial.

**Theorem 1.** For every such pair of permutations the full contraction
is
\[
 Z=\sum_z\prod_{C\in\mathrm{cyc}(\tau)}
 \left(\prod_{i\in C}(1+z_i)(7+3f_i)
               +\prod_{i\in C}[-(1-z_i)]\right).                 \tag{1}
\]
In particular at zero, for one ring and **any** permutation \(\pi\),
\[
                      \#F=27^m+(-1)^m.                           \tag{2}
\]
With \(h\) rings at zero the count is a two-state model on the rings
with one directed edge per matching occurrence, and interaction
\[
                        J=\begin{pmatrix}27&7\\-3&-1\end{pmatrix}.
                                                                    \tag{3}
\]
It is a genuine interaction, of determinant \(-6\).

**Proof.** Let \(d=[u_2=0,u_3=1]\). Leave \(z,d,y,x=y_{\tau i}\)
open. Summing the four private bits subject to the other five clauses
gives the table with row index \(2z+d\) and column index \(2y+x\)
\[
             \begin{pmatrix}
              1&6&2&5\\1&2&1&2\\7&7&7&7\\3&3&3&3
             \end{pmatrix}.                                     \tag{4}
\]
For a direct check sum over \(u_1,\ldots,u_4\) the product of
\([d=[u_2=0,u_3=1]]\) and
\(\prod_{j\ne2}(1-[u_j=0][u_{j+1}=b_j][u_{p_j}=c_j])\).
Every nontrivial flattening of (4) has rank at least two over the
rationals. The four singleton ranks are two. The ranks for
\(xy|dz,xd|yz,yd|xz\) are \(3,3,2\) respectively, by elimination.

Regard each row as a two by two matrix in \(y,x\). Use the integral
basis with columns \((1,1)^t,(1,0)^t\). The entries \(a,b,c,d'\)
in row-major order become \(c+d',c,a+b-c-d',a-c\).
Applying this to (4) gives
\[
             \begin{pmatrix}
               7&2&0&-1\\3&1&0&0\\14&7&0&0\\6&3&0&0
             \end{pmatrix}.                                     \tag{5}
\]
At fixed \(z\) add the demand-zero row to \(f\) times the demand-one
row. The resulting matrix is upper triangular with diagonals exactly
as in (1). In the cyclic trace every strictly upward move would
require a later downward move. This proves (1) **before summing the
exported bits**. The basis has determinant \(-1\), so the proof
works at all precisions, with no division loss.

At zero let \(s_i=0,1\) be the chosen diagonal, constant on a ring.
Write \(g_0(z)=1+z,\ g_1(z)=1-z,\ h_0(f)=7+3f,\ h_1(f)=-1\).
For each matching edge \(i\to j\) the remaining sum is
\(\sum_{z=0,1}h_{s_i}(z)g_{s_j}(z)=J_{s_i,s_j}\). The bijection
ensures exactly one use of each such sum. This proves (3) and (2).
For two rings of length three, a permutation staying inside the rings
gives \(19682^2\), while six crossings give
\(27^6+1+2(-21)^3\). In fact the former is \(27^6+1-2\cdot27^3\).
Thus matching placement matters. \(\square\)

## 2. Dense reads and damaged rings

**Theorem 2.** In (1), at any retained disc, a fixed phase word
costs \(\sum_P 2^{|J_P|}\operatorname{poly}(M)\) time and polynomial
space, including all coefficients at polynomial precision, for
packets of size at most \(L\). There are \(2^h\) words. More generally
allow \(k\) sites with arbitrary local tables on the same four
indices. If a damaged ring has runs of good sites of lengths
\(\ell\) between successive exceptions, include zero-length runs.
Let \(h_0\) count undamaged rings. The time exponent is at most
\[
  O\left(L+\log M+h_0+k+\sum_{\mathrm{runs}}\log_2(1+\ell)\right)
  = O\left(L+\log M+h_0+k\log_2(2+m/k)\right),                   \tag{6}
\]
using zero for the last term at \(k=0\). Arithmetic has polynomial
cost per operation. For \(R=\log_2 M\), \(L=2^{O(\sqrt R)}\),
this attains \(O(M/R^{11/20})\) when \(h_0=O(M/R^{11/20})\) and
\(k=O(M/(R^{11/20}\log R))\). At zero the \(L\) cost disappears.

**Proof.** For good rings multiply, over packets, the numbers
\[
 \sum_{z_{J_P}}\prod_{j\in J_P}g_{s_j}(z_j)
                  \prod_{i\in I_P}h_{s_i}(f_i(z_{J_P})).          \tag{7}
\]
Every row in a packet uses the *same* column word, including in
mixed monomials and repeated reads. Multiplying polynomials in
the same disc variable retains the Cauchy correlations. The result
also holds with any fixed number of polynomial-degree global markers
that preserve the displayed local form.

In the general case expand the trace on its basis indices. At each
exception choose the entering and leaving states. This costs at most
\(4^k\), checking consistency on empty runs. On every good run a
nondecreasing path is required. Between fixed endpoints it is
constant or has one upward step, with at most \(1+\ell\) choices.
At each exception and each upward step guess the physical \(z_i\)
once, at most \(2k\) bits. Its column uses the guessed value and
has no additional weight. Its row inserts the indicated matrix
entry at that bit as an affine function of the actual read. All
other sites use (7). This handles even a row and its own exported
bit in different packets. Multiply and sum as before. Concavity
gives the last bound. All choices can be streamed. \(\square\)

This is a sufficient test for a general ring of two-state response
tables. One may use different integral invertible bases on different
wires, provided the adjacent changes cancel. Both demand matrices
for both exported values must become upper triangular, and each
diagonal as a table of exported bit against demand must be a product
over the working ring. An integral rank-one table can be split via
a primitive row. At fixed geometry (4) and fixed \(c_2=0\), enumeration
of the \(2^{11}\) sign choices for \(b,c\) gives 30 triangular and
four passing both diagonal tests in this basis.

**A stronger counting-point rule.** At zero drop both diagonal
separability tests entirely. For a fixed basis path keep the chosen
entry \(Q_i(z_i,z_{\pi i})\), including at exceptions and upward
steps. Sum it by the ordinary product of traces of two by two
matrices around the cycles of \(\pi\). This removes the need to
guess *any* exported value, and gives (6) for all 30 triangular
signings in arbitrary combinations, with the others counted as
exceptions. It also works for arbitrary functions of a single
matching variable. For a dense read the second variable is no
longer a Boolean matching partner. The following packing bypasses
that limitation if selected before deformation.

**Theorem 2b (dense reads for all 30 signings).** Choose an integer
\(s\ge L\) with \(L=o(s)\) and \(r^a s=o(m)\), with the full labels
of [cycle pins](cycle-pins.md), \(r=2^u,a=2u,L=2^a\).
There is a deterministic packing of the active matching independent
of signs and shifts for the solver after ring expansion. For all
30 triangular signings mixed arbitrarily, even with \(k\) exceptional
tables, the exponent at full polynomial precision is
\[
 O\big(s+m/s+\log M+h_0+k\log_2(2+m/k)\big).                     \tag{8}
\]
In particular one can use \(s=\lceil\sqrt m\rceil\) for the
parameters of cycle pins. The original ring wires may run between
different symbols here. They must be summed by (5) first, so this
packing is for the reduced solver.

**Proof.** Partition each long **matching** cycle of \(\pi\) into
consecutive pieces of size at most \(s\). Keep shorter cycles intact
and bundle the pieces greedily to size at most \(2s\). There are
\(O(m/s)\) batches and \(O(m/s)\) matching edges between them.
Make packets on internal matching edges separately within each batch.
For each crossing edge use a singleton with holes, picking its slot
bits according to the required orientations in coordinates where
the endpoint letters differ. One can combine crossings in any
orientation-compatible packets. Guess and check the exported variable
of each crossing head once. This costs \(O(m/s)\) bits. Then every
crossing row is known as a function of the common polynomial variable.

Here is the full-word accounting. Give every site of a batch the
same word on both its ports, balancing batch sizes greedily among
the \(r^a\) words. Each word receives at most \(m/r^a+2s\) sites.
Round internal packets per batch, then top up the diagonal words
to a common multiple of \(L\). Their total overhead is
\(O(r^a s+(m/s)L+r^a L)\). Crossing packets cost at most
\(O((m/s)L)\) slots. Total padding is \(o(m)\). Each symbol
has at most \(r^{a-1}(m/r^a+2s)=(m+o(m))/r\) real ports on
either side at each coordinate. This meets the packet conditions
of the [source lemma](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
on the reduced matching. The square root choice works since
\(r^{2a}\le M^{1/16}\) and \(L=M^{o(1)}\).

For a fixed basis path every remaining factor is the selected
entry \(Q_i(z_i,f_i)\). An internal row uses only bits of one
batch. A crossing row uses its own bit and a known polynomial.
Sum all unguessed bits in each batch independently in time
\(2^{2s}\operatorname{poly}(M)\), retaining actual repeated reads,
then multiply the resulting polynomials. This needs **no**
diagonal rank assumption. The number of paths is bounded as in
Theorem 2. This proves (8). In particular global correlations
through the long ring are carried by its state path, even if the
matching is chosen to expand across every balanced cut. \(\square\)

**Subsequent improvement.** [Long reads, Section 3](long-reads.md)
replaces the batching cost \(s+m/s\) in (8) by \(L\) by ordering
packets along the matching cycles and contracting their endpoint bits.

### Exact limit of changing each wire basis independently

**Proposition (finite sign classification).** Within the same 2048
signings, allowing independent rational bases on all ring wires
still leaves exactly the original four choices per site on a closed
ring for the triangular and both-diagonals-separable test. This
statement fixes the private summation, exported variable, open
clause and the geometry. It tests each local table separately.

**Proof with finite enumeration.** Write the table as \(T\), with
four row matrices \(M_{zd}\). Let \(l,r\) be the first column lines
of the bases to its left and right. Upper triangularity is equivalent
to \(M_{zd}r\subseteq l\) for all four rows. Thus the kernel of \(T\)
must contain the vectorization in row order of \(h r^t\), where the
nonzero covector \(h^t\) annihilates \(l\). Full rank excludes this.
In rank three the kernel is one line. Reshape its cofactor vector as
a two by two matrix. Determinant zero gives the unique pair of
lines, by taking a nonzero column for \(h\) and nonzero row for
\(r^t\). Complete primitive representatives to unimodular bases
by Bezout. Any other completions only rescale the two diagonals
independently, by upper triangular changes on the left and right.
Test the two diagonal determinants in the exported and demand bits.

In the four rank-two cases the matrices are \(A,J_0,7J_0,3J_0\)
with \(J_0\) all ones. If both diagonal tests pass, on each diagonal
the transformed entries \(a,j\) satisfy \(j(3a-7j)=0\). The
nonzero rank-one matrix \(J_0\) in triangular coordinates has a
zero diagonal entry. If both its diagonal entries vanish, then
the mixed determinant coefficient of \(A+tJ_0\) vanishes, contrary
to \(A_{00}-A_{01}-A_{10}+A_{11}\ne0\). Otherwise one diagonal of
\(3A-7J_0\) vanishes, contrary to its nonzero determinant.
Both inequalities are checked in the enumeration.

For reproducibility, loop over \(0\le b,c<64\) with bit two of
\(c\) zero, evaluate (4) with those signs and apply the preceding
integer tests. The [checker](../experiments/ring_response.py)
finds 1602 full-rank, four rank-two, and 442 rank-three tables.
Of the latter, 96 fail the line condition and 258 more fail a
diagonal test. The 88 remaining cases have the following line pairs.

| \(l\) | \(r\) | multiplicity |
|---|---|---:|
| (1,1) | (1,1) | 4 |
| (1,1) | (1,-1) | 64 |
| (1,2) | (1,-1) | 14 |
| (2,1) | (1,-1) | 2 |
| (1,1) | (1,-2) | 2 |
| (1,1) | (2,-1) | 2 |

The right line must be the next left line. Only the first row
can close, proving the proposition. In particular 84 apparent
local improvements disappear when the common wires are restored.
\(\square\)

## 3. Why this can save information on every balanced cut

**Theorem 3.** There are connected cubic formulas from Theorem 1
on one ring of every sufficiently large size with (2), whose
satisfaction indicator on the original variables has matrix rank
\(2^{\Omega(m)}\) over every field across **each** partition into
two sets of size at least \(2m\). This concerns the table before
summing assignments. Formula (2) computes the sum directly.

**Proof.** Take \(\tau\) a single cycle. There is a fixed-point-free
\(\pi\) such that every site set of size in \([m/4,3m/4]\) has
at least \(m/64\) crossing directed arcs in the union of the two
permutations. Here is an elementary existence proof. The sets with
at most \(m/64\) changes along the ring number at most
\(2\sum_{i\le m/64}\binom mi\). For any one such set \(S\) the
image \(\pi S\) is uniform at its size. The probability of at most
\(m/64\) crossing matching arcs is at most
\(\sum_{i\le m/64}\binom mi/\binom m{|S|}\), since the crossing
count is the symmetric difference size. Writing \(H\) for binary
entropy, the product bound is at most
\(2(m+1)2^{m(2H(1/64)-H(1/4))}=o(1)\).
The binomial upper bound follows by weighting the lower tail
with a Bernoulli law of parameter \(1/64\), the lower bound by
the largest term of the law of parameter \(|S|/m\).
Also \(H(1/64)<1/8,\ H(1/4)>1/2\), using
\(-(1-p)\log_2(1-p)\le p\log_2 e\).
The probability of no fixed point is at least \(1/3\) for \(m\ge3\)
by inclusion-exclusion through the third term. Thus both properties
can be imposed together.

If at least \(m/1024\) sites are split, greedily retain a nonadjacent
subset losing a factor at most five. Give all unretained variables
the value one. All exterior clauses are satisfied, including the two
outgoing clauses of each retained site. Within a split site, choose
a separated pair in the spanning tree below, and fix all other
variables by the indicated word, ignoring its two free positions.
The last column is the truth table in lexicographic pair order.

| pair | word | table |
|---|---|---|
| 02 | 000110 | 1011 |
| 03 | 000010 | 1101 |
| 04 | 010000 | 1110 |
| 12 | 000010 | 1011 |
| 35 | 010000 | 1101 |

Every restricted factor has determinant \(\pm1\), giving the product
rank. If fewer sites are split, each side has more than \(m/4\)
whole sites. Apply expansion to the whole sites on the first
side and discard arcs incident to split sites, at most \(4m/1024\).
Greedily retain an induced matching of linear size, ignoring
orientations and parallel copies when forming adjacency. Each chosen
edge removes at most 40 directed arcs incident to the closed
neighbourhood of its endpoints.

For a selected ring arc let its tail vary bit 5 and its head vary
bit 0, all other bits one. Only the forbidden pair 00 on that arc
is excluded. For a selected matching arc vary tail bit 2 and head
bit 5, all others one. Again only pair 00 is excluded. In both cases
the four internal clauses hold for all choices. Other arcs even on
the same pair are harmless: ring tests need a zero at the tail's
bit 5 and head's bit 0, matching tests need a zero at the tail's
bit 2 and head's bit 5. Only the chosen test can meet both
conditions. This gives another tensor product of unit determinant
matrices, proving the claim. \(\square\)

## 4. Verification

Run `python -B experiments/ring_response.py` from the research root.
The [script](../experiments/ring_response.py) writes the
[integer tables and hashes](../results/ring_response.json).
It compares (3) with the direct conditioned trace for all 617
permutation pairs through four sites, including full formula truth
tables through two sites. Six-site tests at four disc evaluations
compare explicit shared assignments with (7) and its exception
version modulo \(2^{112}\), including two exceptional rows in
different packets from their own exported variables. In addition
to these 16 tests, ten eight-site tests cover all 30 triangular
signings in mixtures. They check the batch summation at \(T=17\)
with two crossing columns and common dense reads against uncompressed
traces. They test the arithmetic, with no claim about asymptotic
label loads from tiny examples.
The note and [companion](one-switch.md) have no Lean certification.
