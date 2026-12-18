# Cancelling the odd sector of two parallel chains

This continues [Signed chains](signed-chains.md), at the ordinary
integer counting point. Every external literal is positive. Every
chain here has rank two, even after all internal signs are inspected.
The algorithm works with one fixed formula. Its costs include every
position of the loop expansion.

## 1. The square tensor

Use four alternating return wires per square. Direct a chain from
the square containing its output end to the square containing its
input end. This orientation is a bookkeeping convention. A square
has two ends of each kind. Order its four actual wire bits as
\((i,j;k,l)\), with output words \(ij,kl\) and input words
\(ik,jl\). Keep this order when specifying the internal swaps.
Let \(p\) be the number of squares. The \(2p\) chains have lengths
\(\ell_e\ge2\) and swap parities \(\epsilon_e\in\{1,-1\}\)
in the stated orders. They use \(n=2\sum_e\ell_e\) SAT variables.
The special case of length two uses eight variables per square.

At one, by [Split pairs, (2)](split-pairs.md), twice the chain
table is
\[
  3^{\ell_e-2}UV^t+\epsilon_e JJ^t,\qquad
  U=(2,1,1,2)^t,\quad V=(2,3,3,4)^t,\quad J=(0,1,-1,0)^t .
\]
Use bit zero for the first term. For two output selections
and two input selections (rows and columns), summing the four
actual bits gives
\[
  2\begin{pmatrix}
     165&0&0&3\\
     0&9&-9&0\\
     0&-9&9&0\\
     -1&0&0&1
  \end{pmatrix}.
\]
For example each entry is
\(\sum_{i,j,k,l} O_a(ij)O_b(kl)I_c(ik)I_d(jl)\) with
\(O=(U,J), I=(V,J)\). Negate bit one at the first end
of each kind, absorbing the two port signs into the incident
edge weights. This gives
\[
 W=\begin{pmatrix}
 165&0&0&-3\\
 0&9&9&0\\
 0&9&9&0\\
 1&0&0&1
 \end{pmatrix},\qquad
 Z=2^{-p}\sum_x \prod_v W_v(x)
                 \prod_e a_e^{1-x_e}t_e^{x_e}.                 \tag{1}
\]
Here \(a_e=3^{\ell_e-2}\), \(t_e=\epsilon_e\) times the two
incident port signs. Any assignment of \(t_e\) is possible by
actual swaps. All weights are integers until the single final
division. For a connected graph every one of the \(2^{p+1}\)
even configurations has nonzero weight, since the binary
incidence rank is \(p-1\) (use a spanning tree).

## 2. A second cancellation with no individual rank drop

Join the two output ports of a square \(s\) to the two input
ports of another square \(t\) by equal-length chains with
opposite \(t_e\). Leave the input pair at \(s\) and the output
pair at \(t\) exposed. Call these two squares a block.

**Theorem 1.** The two exposed input bits agree, and the two
exposed output bits agree, on the support of the contracted
block. In the order output bit then input bit, its table is
\[
 K_a=
 \begin{pmatrix}165&-3\\1&1\end{pmatrix}
 \begin{pmatrix}a^2&0\\0&-1\end{pmatrix}
 \begin{pmatrix}165&-3\\1&1\end{pmatrix}
 =
 \begin{pmatrix}27225a^2+3&-495a^2+3\\165a^2-1&-3a^2-1\end{pmatrix}.
                                                               \tag{2}
\]
In particular \(\det K_a=-28224a^2\). For arbitrary positive
length factors \(a_1,a_2\) and signs \(t_1,t_2\), annihilation
of the odd sector holds **exactly** when
\(t_1a_2+t_2a_1=0\).

**Proof.** In the odd sector the middle states 01 and 10 both
have coefficient \(9^2\) at every pair of odd boundary words.
Their signed sum is \(81(t_1a_2+t_2a_1)\). The even sector is
the stated product, unaffected by exchanging the parallel edges.
The two sectors do not mix by (1). This proves the test and
the determinant. The nonzero determinant retains a genuine
interaction between the passing bits. \(\square\)

**Corollary 2.** Cover the graph by \(g=p/2\) such blocks,
and connect the remaining \(2g\) chains by an arbitrary
bijection between the remaining output and input ports. These
chains may have arbitrary lengths and swaps. The bipartite
multigraph on the exposed pairs has degree two. Assign one
bit \(y_C\) to each of its \(d\) cycles, double edges included.
Write \(C_s,C_t\) for the cycles containing the exposed ends
of a block. The full scalar is
\[
 4^g Z=\sum_{y\in\{0,1\}^d}
  \prod_{(s,t)} K_{a_{st}}(y_{C_t},y_{C_s})
  \prod_C \begin{cases}
     \prod_{e\in C} a_e & y_C=0,\\
     \prod_{e\in C} t_e & y_C=1.
  \end{cases}                                                 \tag{3}
\]
Equality of the two exposed bits propagates around each cycle.
Every choice of the cycle bits has exactly one completion on
the remaining chains, and (2) has already summed all parallel
choices. This proves (3), including self-interactions. The
formula needs \(2^d\operatorname{poly}(n)\) time and polynomial
space by enumeration. In the connected case the previous
cycle excess is \(2g+1\), even at \(d=1\). With \(d=1\)
and all lengths two, the exact count is
\[
      4^{-g}\big(27228^g+(-4)^g \prod_{e\in C}t_e\big)
        =6807^g+(-1)^g\prod_{e\in C}t_e .                       \tag{4}
\]

The interaction graph on the cycles can be **any** directed
multigraph of equal positive in- and out-degree at each vertex.
Give each arc one block, with the exposed output at the tail
and the input at the head. At each vertex the two kinds of ends
are equinumerous, so connect them alternately in one cycle.
Conversely every alternating cycle enforces this balance.
When the underlying interaction graph after merging parallel
edges and removing loops is a forest, even linear \(d\) costs
only polynomial time: combine parallel tables entrywise,
absorb loops into unary weights, and sum leaves with binary
messages.

## 3. Symmetrizing genuinely dense crossing packets

For the moment fix a packet layout on **all** \(M=8g\) real
return wires. Put the eight wires of each block into one packet.
Give each square a two by two array of real slots. Require that
permuting its two rows or its two columns simultaneously at
both ends of the wires is legal. The arrays need not be isolated
from other arrays in the packet.

Use the affine Cauchy deformation of [Signed chains](signed-chains.md)
with common shift \(T\), evaluating each input vector on the
two deformed reads. Thus \(V(f,g)=2+f+g,\ J(f,g)=g-f\).
Independently in each square average over the four permutations
generated by exchanging its rows and exchanging its columns.
Average the **value**, including all uses of a column, not the
Cauchy entries. Denote the resulting polynomial by \(\bar Z(T)\).
Every term is a legal simultaneous placement with the same
original matching at zero. In particular \(\bar Z(0)=Z\).

**Theorem 3.** For any \(1\le L/8\in\mathbb N\) with the above
packing, all coefficients of \(\bar Z(T)\) can be recovered in
polynomial space in time
\[
                 2^{O(L+d)}\operatorname{poly}(n).
\]
One may break up to \(h\) blocks by changing one parallel length
or swap parity in each, with exponent \(O(L+d+h)\). There is
no truncation of the crossing modes.

**Proof.** Regard a packet as a tensor of all its selection bits
before imposing any chain identifications, leaving the chain
weights outside. At fixed slots one can enumerate the physical
column word and compute all the input reads from that same word.
Before the port signs of (1), swapping the two rows of one square
sends its entry \(P_{ab,cd}\) to
\((-1)^{c+d}P_{ba,cd}\), with every other index fixed. Indeed the
output words exchange, and both input words reverse, giving a
minus for each \(J\). Relabel the summed actual column bits
along with their slots. All other reads continue to see the
same slot word. Swapping the columns similarly gives
\((-1)^{a+b}P_{ab,dc}\). The same identities therefore hold
as invariances of the averaged tensor.

If just one pair has odd weight, swapping the other pair fixes
its word and gives a minus. Thus the entry vanishes. When both
are odd, exchanging either pair gives a minus, removed exactly
by the two port signs of (1). Hence at any square the four odd
configurations have identical gauged values, even conditional
on every other selection. Now join the two parallel chains.
In the odd sector the two choices differ by the product of
chain signs, cancelling precisely as in Theorem 1. Both exposed
pairs must be constant, without requiring the packet tensor
to factor over squares.

For a fixed assignment to the \(d\) cycle bits, every external
selection is known. Sum the parallel even choices **inside**
the owning packet, including their weights. Multiply the packet
answers and all remaining chain weights. Enumerating its column
bits, internal indices and local permutations costs \(2^{O(L)}\)
per packet. Equivalently one can use a single canonical layout
per packet and project its selection tensor by the two signed
swap identities above. A broken block can have four arbitrary
exposed bits. Remove the equality constraints at its two
ends, cutting the cycles into at most \(d+2h\) components.
Enumerate one bit per component and sum all internal choices
at the broken blocks locally.

With the unhalved raw packet tables the division is \(2^{2p}\)
for chain normalization and \(4^p\) for the placement average.
To compute \(H\) binary digits at an integral shift where the
individual Cauchy entries have odd reduced denominators, first
clear the odd denominators or use \(H+4p\) bits before division.
This guard budget computes the scaled rational value with
absolute error divisible by \(2^H\) in the binary valuation.
The average need not itself be integral at arbitrary shifts.
For exact coefficients use integer evaluations at
\(0,\ldots,M(2L-1)\), clear \(\mathcal C'(0)^M\) as well,
and reconstruct by rational interpolation. All integers have
polynomial bit lengths by the product formula. \(\square\)

**Crossing layout.** Take \(u,r,a,L\) as in Signed chains,
with \(M=8g\) large. Use \(L/8\) blocks per packet except
possibly the last. Within a packet let the three low coordinates
be diagonal, and let each higher coordinate use two distinct
symbols with orientation specified by its slot bit. Use the
same high bits on all eight slots of one block. Each square
then has a common row label and a common column label, as
required at both actual ends after the chain expansion.
Different squares need no common labels across their internal
chain indices, which are not deformed. For packet \(j\) use
symbols \(j\bmod r\) at diagonal coordinates and
\(\{j,j+1\}\bmod r\) at the others. In each coordinate a symbol
has load at most \(2L\lceil\lceil M/L\rceil/r\rceil\le3M/r\)
on either shore for large \(M\). The packet count is at most
\(3M/L\). All four permutations are legal independently. Thus
even full packets can have every wire crossing in every high
coordinate. The theorem uses freedom to choose and symmetrize
placements. It does not compute a prescribed unsymmetrized
polynomial by this projection.

## 4. An involution without parallel chains

There is a useful general test for cancellation. Consider any
block of squares with boundary chain ends, with the same full
physical model as in Section 1. Assume an involution of its
squares and internal edges that preserves incidence and direction,
keeps the exposed selections fixed, and preserves lengths.
Permutations within each pair of ports are allowed. Put
\(t_e=(-1)^{b_e}\) and \(\delta_e=b_e+b_{\tau e}\) modulo two.
For equations let \(D\) be the binary incidence matrix on
internal edges, \(B\) that on exposed half-edges. Loops have
zero internal column. At boundary word \(y\), even selections
satisfy \(Dx=By\).

**Proposition 4.** If \(D^tu=\delta\), the block response is
supported on
\[
                       u^t B y=0.                              \tag{5}
\]
This test also holds in any ambient tensor invariant under the
permitted action on the block. If \(\delta\) is outside the row
space of \(D\), then on any nonempty fiber the sign ratio takes
both values, so a uniform minus sign on that fiber cannot follow
from this involution. Multiple certified equations can be imposed
at once, with no commutativity requirement.

Indeed the gauged \(W\) is symmetric separately in the two ports
of each kind. The involution permutes the internal sums with
weight ratio \((-1)^{\delta^t x}\), equal to
\((-1)^{u^tBy}\) on the fiber. This forces zero for odd right
side. Outside the row space, binary elimination gives a kernel
direction changing the sign. Applying each vanishing conclusion
separately proves the last statement. In a connected block
with four exposed ends and no other restrictions, total boundary
parity is one equation already; (5) can be independent of it.

**Explicit construction.** Use squares \(s,A_0,A_1,B_0,B_1,
C_0,C_1,t\). Take arcs
\[
 s\to A_i,\quad A_i\to B_j,\quad B_i\to C_j,\quad
 C_i\to A_i,\quad C_i\to t \qquad(i,j=0,1)
\]
with each distinct arc once. All lengths are two. Only
\(s\to A_0\) has negative gauged sign. Leave the two inputs of
\(s\) and the two outputs of \(t\) free. Exchanging subscripts
0 and 1 simultaneously is the required involution, with
\(\delta\) equal to the cut of \(s\). At \(s,t\) choose the
exposed port permutation to be the identity. Hence the two
exposed input bits agree. Total parity gives the same for the
output bits. This block has neither parallel arcs nor opposing
arcs. Summing (1) on the fourteen internal arcs gives the
unscaled even matrix
\[
 \begin{pmatrix}
 549734317588531200&-9994760222143488\\
 3331859526900224&-60576787343872
 \end{pmatrix}.                                               \tag{6}
\]
Its determinant is \(-1786956867745172213465088\). The finite
computation is reproduced below. Thus a real interaction survives.
In (3) replace \(K\) by (6) and \(4^g\) by \(2^{8g}\) for
\(g\) such blocks. Take a single alternating cycle of remaining
chains through all \(g\ge2\) blocks, so the remaining arcs are
distinct as well. The original graph is connected with \(8g+1\)
independent cycles, all \(16g\) chains have rank two, and only
two terms remain. For general \(d\) the interaction description
and bound of Corollary 2 apply verbatim with the new normalization.

**Dense version.** Keep the 32 slots of each block together and
take the five low coordinates diagonal in the layout of Section 3.
In addition to averaging within each square, average the slot
assignments of whole squares under the subscript exchange, with
one independent choice per block. After the first average and
port signs, both port permutations act trivially on surviving
words. A whole-square exchange now simply permutes the square
arguments, since the sign convention on all squares is identical.
The second average makes the packet invariant under this action,
including conditional on all other arguments. The proof of (5)
therefore holds at the common shift. Summing all internal
selections inside each packet proves the same \(2^{O(L+d)}\)
bound with \(L\) a multiple of 32. Use one further guard bit
per block if evaluating the scaled average in binary precision.
The whole-square symmetry acts on the **placement**, not on the
signs of the given formula. This distinction is necessary at
zero as well.

## 5. How frequently does the cycle count stay small?

For any of the two fixed block types let the remaining matching
be an arbitrary uniform bijection of the \(2g\) ports. Its
number \(d\) of alternating cycles satisfies
\[
        \mathbb E\,2^d=\prod_{i=1}^g\frac{2i}{2i-1}
                  \le g+1 .
\]
Pull the fixed input pairing back through the bijection. This
is a uniform perfect matching on the output ports. Inserting
the last output pair, one of \(2i-1\) choices matches its own
two ports and creates a cycle. The other choices subdivide
one of the \(i-1\) matching edges in either order, preserving
the cycle count. Deletion is unique. This proves the product
by induction and \(2i/(2i-1)\le(i+1)/i\) proves the bound.
Consequently the expected cost is polynomial at zero and
\(2^{O(L)}\operatorname{poly}(n)\) at the symmetrized shifts,
over this matching distribution. The formulas themselves hold
for every matching. In particular \(d=O(n/(\log n)^{3/5})\)
suffices for the desired exponent even with a prescribed
matching. Large \(d\) with a general interaction graph, and
unstructured graphs lacking the involutions, remain open.

## 6. Large cuts on the original variables with only two terms left

**Theorem 5.** For either block type, for all sufficiently large
\(g\), there exist connected instances with every chain of length
two, \(d=1\), and the following property. Every partition of the
original \(n\) variables with at least \(n/3\) on each side gives
a satisfaction-table flattening of rank at least
\(2^{g/200000}\) over every field. At zero their entire count uses
just the two terms in (3) or its eight-square version. Their
symmetrized dense sums use the bound of Theorem 3. This is a
statement about the original Boolean truth table; no assumption
on Newton mode ranks is needed.

**Proof.** Use a uniform bijection between the remaining \(2g\)
ports. For a fixed set of \(k\) blocks with \(g/4\le k\le3g/4\),
the number of crossing external chains is the symmetric difference
between a uniform \(2k\)-subset and a fixed \(2k\)-subset.
By a union bound the probability that some such set has at most
\(g/32\) crossing chains is at most
\[
  2^g(2g+1) 2^{2g(H_2(1/64)-H_2(1/4))}.
\]
The numerator counts flip sets in a Hamming ball, and the
denominator uses the largest term of the binomial distribution
with mean \(2k\). This is exponentially small since
\(H_2(1/64)<1/8,\ H_2(1/4)>3/4\).
The insertion argument gives
\(\Pr(d=1)=\prod_{i=2}^g(2i-2)/(2i-1)\ge1/g\).
Thus both requirements hold together, and the single cycle
connects every block. For the eight-square version the graph of
squares is simple even with orientations forgotten.

Make a graph on variables by joining the two variables in each
pair and joining each variable to its external reader (the
variable \(x\) at the clause \(\neg x\lor x'\lor y\) for a
read \(y\)). Its maximum degree is three. In length two place
the first pair at the input square of the chain and the last
pair at the output square. Each square connects its four pairs
by the four reads. Each internal chain joins its squares by
two more reads. Thus each block is connected on its own variables,
and all blocks have the same size. If at least \(g/256\) blocks
are split then at least that many graph edges cross. Otherwise
there are at least \(g/4\) whole blocks on each side. Apply the
expansion bound to the whole blocks on one side and discard
at most \(4g/256\) arrows touching split blocks. Again there
are at least \(g/256\) crossing variable edges.

To verify rank, consider the graph on pairs joined whenever
one reads the other. It has maximum degree four. All reads
go from a first pair to a last pair within the chain or from
a last pair to a first pair along a square, in the direction
from supplying variable to reader. There is no return between
the same two pairs because no chain joins a square to itself.
Each pair has at most six incident variable graph edges including
its own pair edge. For each crossing variable edge take the two
pairs on its read, or, for a sibling edge, its own pair and the
pair supplying the first sibling's read. Select these two-pair
sets greedily with distance at least two between sets. A pair
belongs to at most eight candidate sets: its own sibling edge,
at most four read edges, and at most two supplied sibling
tests. Each choice therefore eliminates at most \(10\cdot8\)
candidates. This leaves at least \(g/(256\cdot80)\) tests.

Set everything outside the chosen sets to one. A crossing read
test keeps its reader \(x\) and supplier \(y\) free, sets the
reader's sibling to zero and the supplier's sibling to one.
The only remaining constraint is \(\neg x\lor y\). For a
crossing sibling test set the first incoming bit to zero and
its supplier's sibling to one. The second incoming bit is one
even if it comes from the same supplying pair. The remaining
constraint is \(\neg x\lor x'\). In both tests the supplying
pair has both its own inputs one by absence of a reverse read
and separation of the sets. All other pairs are equal or have
the stated restriction. Each test has determinant one up to
ordering. Taking the tensor product gives the asserted rank.
\(\square\)

## 7. Removing a full bit per remaining cycle

Consider (3) with all lengths two. Use one arc per block from
the output cycle to the input cycle and let \(s_i\) be the product
of external signs around cycle \(i\). Write \(k_i\) for either
directed degree, loops included. The weights \(K_1/4\) are
\[
            H=\begin{pmatrix}6807&-123\\41&-1\end{pmatrix}.
\]
Let \(A\) be the binary symmetric adjacency of the cycle graph
with both directions counted, loops omitted and multiplicities
reduced modulo two.

**Theorem 6.** For every remaining wiring,
\[
  2^d\mid Z,\qquad
  2^{-d}Z\bmod2=\det_{\mathbb F_2}\big(A+
                    \operatorname{diag}([s_i=1])\big).          \tag{7}
\]
For \(1\le h\le g\) one can compute \(Z/2^d\bmod2^h\)
in polynomial space and
\(2^{O(h\log(2+g/h))}\operatorname{poly}(n)\) time.
In particular this recovers the low \(d+h\) bits of the **final**
answer, even at linear \(d\). For \(h=O(g/((\log g)^{3/5}
\log\log g))\) the time exponent fits the target.

**Proof.** Use odd denominators throughout. With
\(a=6807,\ r=41/a,\ t=-123/a,\ \eta=147/1681\)
we have
\[
             H_{xy}=a r^x t^y(1+4\eta xy).
\]
Indeed \((-1)a/(-123\cdot41)-1=1764/5043\), so
\(\eta=441/5043=147/1681\).
Set \(u_i=s_i(rt)^{k_i}\), \(m_i=(1+u_i)/2\). These are
binary integers in the sense of odd denominators since every
\(u_i\) is odd. For an edge set \(F\) let \(V(F)\) be its
touched vertices. Summing the spins after expanding the factors
gives the exact identity
\[
 \frac{Z}{2^d a^g}=\sum_F
  2^{2|F|-|V(F)|}\eta^{|F|}\prod_{i\in V(F)}u_i
                    \prod_{i\notin V(F)}m_i.                  \tag{8}
\]
The exponent is nonnegative and is zero exactly for matchings
without loops. Also \(rt=-5043/6807^2\equiv1\bmod4\).
Thus \(m_i\bmod2=[s_i=1]\). In the determinant expansion over
the binary field, cycles of length at least three cancel with
their reversals (reverse the one containing the least eligible
vertex). The remaining terms are exactly the matchings with
monomer weights \(m_i\). This proves (7).

For a connected component of \(F\) having \(e\ge2\) edges,
its exponent is at least \(e-1\ge e/2\), and an isolated loop
costs one. Thus the union \(B\) of all components other than
ordinary isolated edges has at most \(2(h-1)\) edges for any
surviving term. Enumerate these unions, rejecting any with an
isolated ordinary edge. On the remaining vertices sum all
matchings with monomer weights \(m_i\) and edge weights
\(\eta u_i u_j\) per copy. There is no division by \(m_i\).
Add a private dummy per vertex joined to its original with
weight \(m_i\). Join every two dummies with weight \(X\).
In the perfect matching sum the coefficient of \(X^j\)
counts matchings of \(j\) ordinary edges with an extra factor
\((2j-1)!!\) from pairing the \(2j\) remaining dummies. This
factor is odd, including the value one for \(j=0\). Divide
coefficientwise then sum. Use the
[small-precision hafnian recurrence](sign-jets.md) in the
polynomial ring modulo \(2^h,X^{d+1}\). Its marked vertex
sets have size at most \(4(h-1)\). The small-set recurrences
can use polynomial space by recomputing the subset splits
only if their combinatorial branching cost is controlled.
Here is an explicit way to avoid storing the subset tables.

With the shuffle signs of that recurrence, the exterior
product of Pfaffian coefficient arrays for upper entries \(W\)
and \(-W\) is the unit array. Indeed a signed perfect matching
on a nonempty set gets factor \((1-1)^{|S|/2}\) on partitioning
its edges. Consequently its correction array is obtained by
one signed subset convolution of the unsigned array with the
Pfaffian array for \(-W\). For unsigned sums on any small set
of \(2k\) vertices sum over balanced bipartitions into \(k,k\)
and take the bipartite permanent on each. Each perfect matching
is counted \(2^k\) times. This last division is safe using \(k\)
additional binary digits on integer representatives, reducing
only after division. Compute the permanent by inclusion-exclusion
on allowed columns in the product of row sums. Thus small sets
take \(2^{O(k)}\operatorname{poly}(n)\) time and polynomial space.
The two subset enumerations for exceptional edges and marked
vertices have the asserted total time. \(\square\)

There is a useful exact description of the missing part. Let
\(S\) be the cycles with bit one, \(k(S)=\sum_{i\in S}k_i\)
and \(b(S)\) the number of directed arcs leaving \(S\). The
number entering is also \(b(S)\). Multiplication of the four
entries of \(H\) now gives
\[
 Z=\sum_S 6807^{g-k(S)-b(S)}(-1)^{k(S)-b(S)}
          (-5043)^{b(S)}\prod_{i\in S}s_i .                    \tag{9}
\]
If every \(s_i=(-1)^{k_i}\), all these terms are strictly
positive. This is achievable by setting one sign on each cycle,
with all others positive. Thus the two orientations of a cut
will not cancel on that family. The same example shows that full
support after the second cancellation is a real issue. It is
still possible to aggregate whole classes at the same cut sizes.
As a check, over all \(2^d\) choices of \(s\), the characters
\(\prod_{i\in S}s_i\) in (9) have nonzero coefficients for all
\(S\), so a sparse character expansion uniform over these signs
cannot discard a subset.

## 8. Reproduction and scope

Run **python -B experiments/square_feedback.py** from the research
directory. The [record](../results/square_feedback.json) contains
source hashes and the following checks.

* The square multiplication and all 100 length/sign combinations
  with both lengths two through six are tested. The 296 comparisons
  of (1) and the compressed graph sum include broken blocks. For
  two blocks all 24 remaining port permutations are checked by
  summing the 65,536 words on actual wires, using tables built
  by direct clause enumeration on the private variables. In this
  last check the sign convention is applied before the physical
  sum, and the output word order is the low bit followed by the
  high bit in the assignment mask.
* The 24 dense tests have two squares, \(L=8,\ T=0,17,-9\).
  All 16 placements are summed separately and compared to the
  canonical projection. Nonzero shifts have common denominator
  seven per row before clearing. At zero all placements agree.
  At each nonzero shift some examples give 16 distinct values.
* For (6) all \(2^{14}\) internal words are tested, with 256
  remaining after parity at the six interior squares. Six
  conditional column words at \(L=32,T=65\) test the final
  whole-square average modulo \(1000000007\). Four have nonzero
  opposite contributions. This conditional test does not sum
  all \(2^{32}\) column words.
* The cycle law is checked over all 41,066 bijections for
  \(1\le g\le4\). The determinant restrictions are checked
  locally. For 120 graphs up to ten blocks the edge expansion
  (8) is compared with direct cycle sums at one, three and
  seven binary digits, including determinant (7). These checks
  use direct edge subsets, not the asymptotic hafnian algorithm.

All results here are mathematical proofs and finite checks,
outside the Lean width theorem. The two-term formula uses
specific local symmetries of the SAT wiring. No bound on the
cost of arbitrary dense profiles follows from these examples.
