# Exact cancellation across a linear number of unfinished clauses

Research note, 15 December 2026. All logarithms are binary. This is a
mathematical argument with [finite tests](../experiments/hidden_sum.py).
We distinguish the undeformed scalar, the Boolean function on assignments
and the deformed tensor on signs. All three will use the same wiring.

## 1. A local identity and its exact scope

Take external variables \(a,b,c\) and private variables \(x,y,z\).
The following four ternary clauses form one unit:
\[
 (a\vee b\vee x),\quad(c\vee y\vee z),\quad
 (x\vee y\vee\neg z),\quad(\neg x\vee\neg y\vee z).
\]
Each private variable occurs once in the first two clauses together,
once in the third and once in the fourth. Let \(A=[a=b=0]\),
\(B=[c=0]\). Write \(D\) for the indicator of the four clauses.
Then, over the integers,
\[
 \sum_{x,y,z} D=6-3A-2B+AB=(2-A)(3-B).                 \tag{1}
\]
Indeed the last two clauses remove 001 and 110. Of the six remaining
words three have \(x=0\), two have \(yz=00\), and one has both.
The interaction in the logarithm of the marginal weight vanishes.
No division is necessary. Arbitrary factors on the external variables
can be retained in this summation, even when they share variables.

**Exact sign test.** Let the two private clauses forbid distinct words
\(f,g\). Allow arbitrary failures \(x=\alpha,\ yz=\beta\) at the
other two clauses, and use the actual failure indicators of the
external literals for \(A,B\). Let \(r,s,t\) count surviving words
in that row, column and intersection of the \(2\times4\) rectangle.
The matrix indexed by \(A,B=0,1\) has entries \(6-rA-sB+tAB\)
and determinant \(6t-rs\). Here \(2\le r\le4\) and \(0\le s\le2\).
It vanishes exactly when

* both deleted words are in column \(\beta\), or
* neither is in that column and the two are in distinct rows.

In the first case the result is \(6-rA\). In the second it is (1).
Of \(28\cdot8=224\) tests, 80 separate. In every other case one
Boolean wire transmitting \(A\) suffices, and is necessary for a
linear product decomposition over the rationals. The criterion for
arbitrary local weights is the determinant test itself, with integral
factorization of a nonzero rank-one integer matrix by dividing out
the gcd of a nonzero row. A repeated forbidden word can be handled
by replacing 6 by 7 and counting that deletion only once.

## 2. Preserving the other interactions

Suppose these private triples are disjoint and have no other occurrences.
Partition the external variables into blocks, with each pair \(a,b\)
in one block. Keep arbitrary additional constraints inside blocks.
Call a unit exceptional if its ends are in different blocks and its
test fails. Write \(f\) for the number of exceptional units,
\(d\) for the largest number incident at a block, \(q\) for the
number of blocks, and \(w\) for the largest local enumeration cost
in bits (log time, with polynomial space). Assume polynomial description
and work precision in the total size \(M\). For the counting case all
weights below are nonnegative integers with polynomial bit length.

**Proposition 1.** The scalar can be obtained in polynomial space with
time exponent
\[
 O\left(w+q\log M+\min\left\{f,\,
       \frac{S}{\sqrt{\log S}}\right\}\right),
 \qquad S=\max(4,2f+1,\lceil d^{10/9}\rceil).            \tag{2}
\]
Here we use the [contraction algorithm in the project
snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex) for the
second alternative, including its degree and packing estimates.

**Proof.** Sum each private triple before communicating any external
bit. Absorb same-block weights and separated factors at their respective
blocks. For an exceptional unit introduce a Boolean wire \(h\), with
\([A=h]\) at its source and \(6-rh-sB+thB\) at its destination.
Sum each external assignment once in its block with the product of
all incident factors. Common variables inside a block are never
copied independently. This gives an exact sum of products of \(q\)
tables on \(f\) bits. One can enumerate the bits directly.

Alternatively put an equality vertex on each wire. Choose one binary
digit per block entry by distributivity, at cost \(O(q\log M)\) in
the exponent. For fixed digit indices we have a bipartite Boolean
network on \(2f\) edges, maximum degree at most \(\max(d,2)\),
with integer sum at most \(2^f\). Isolated blocks are evaluated
separately. Precision \(f+1\) suffices. The snapshot proof uses
\(\Delta=\lceil S^{9/10}\rceil\) in the collision estimate for the
initial labels and throughout recursion. These hypotheses hold here.
An original digit query costs \(2^{O(w)}\) times polynomial overhead,
and never calls the solver recursively. Multiplying the operation and
query count by that cost adds \(O(w)\) to the exponent. Recombine
digits in the original arithmetic. This proves (2). For \(S\) small
one can just use enumeration. \(\square\)

In particular \(f=O(M/(\log M)^{1/20})\), \(d\le M^{4/5}\),
and \(w+q\log M=O(M/(\log M)^{11/20})\) suffice for the target
exponent. The sparsity test applies **after** the sum, regardless
of the number of original clauses running between blocks. For a
specified partition the tests are local. The units in the construction
below can also be found by scanning pairs of clauses with identical
support and checking all remaining occurrences.

## 3. Expansion with the same sign-table geometry

**Theorem 2.** There is an infinite family of connected cubic SAT
incidence graphs, each clause on three distinct variables, with
the following simultaneous properties.

1. Every variable cut between one third and two thirds splits
   \(\Omega(M)\) clauses. For the **fixed** signs below the indicator
   on assignments has minimum linear factorization dimension
   \(2^{\Omega(M)}\) across every such cut, even modulo any \(2^P\),
   \(P\ge1\).
2. With signs allowed to vary, the completely contracted sign table
   at \(T=1+2L\) has the balanced group lower bound of
   [Theorem 14](shift-window.md), including the matching exponent at
   its stated precision scale.
3. At \(T=0\) the scalar for the fixed signs can be computed in
   \(2^{O(\sqrt M)}\) time and polynomial space. The same bound holds
   for arbitrary signs preserving the local separation tests. Changing
   any \(O(M/(\log M)^{1/20})\) units, in arbitrary positions,
   still gives time \(2^{O(M/(\log M)^{11/20})}\) and polynomial
   space. Part 1 persists with the other signs unchanged.

### Wiring

Use \(u,L,m,r\) as in shift-window, Corollary 13. Use \(g=r/2\)
groups on each side and subdivide each right group into \(K=m2^{u^2}\)
blocks, for \(q=gK\) blocks in all. For each **ordered** pair
\(i,j\) of blocks make one unit. Write \(i=(I,p)\), \(j=(J,t)\)
with \(I,J\) right group indices modulo \(g\). Give the unit
left group \(h=I+J\bmod g\). Its external
pair \(a,b\) belongs to \(i\), and \(c\) to \(j\). Use fresh
external variables throughout. Give each private triple block
\(i\). Type 0
comprises the first two clauses, type 1 the third and type 2
the fourth. Partition the external variables of each block
arbitrarily into triples twice for the still missing types 1 and
2, with all these external clauses positive. We specify the
expansion of the two partitions below.

Fixing either endpoint group and \(h\) determines the other group.
There are \(G=q^2\) units, \(6G\) variables, \(6G\) clauses,
and \(M=36G\) real incidences in the subdivided network.
Each left/right label pair owns \(6K^2\) variables. Put them
in \(6K^2/m\) copies of \(m\) variables each with the seven packets
of Corollary 13. The three occurrences of any one variable use
one common copy. Clause triples respect their exact group and type.
Thus all copy frequencies are equal, the copy count is a multiple
of \(q^2\) and its logarithm is \(\Theta(u^2)\).
The sign basis change in Theorem 14 is internal to each group for
this wiring. This proves part 2. Part 3 follows by (1) as every
block has \(s=3q\) external bits. Use (2) for the changed units,
with \(d\le2q\) even if all failures concentrate on a few blocks.
When \(f=0\), multiply the \(q\) local sums directly without digit
choices or a source call.

### A self-contained choice of the two right partitions

For all sufficiently large \(s\) divisible by three one can choose
two partitions of \(s\) elements into triples so that the union
is connected and any subset of size \(w\le s/2\) splits at least
\(\eta w-O(\log s)\) triples, where \(\eta=1/1024\).
Here split triples are counted with their multiplicities.

Indeed take two independent uniform permutations into ordered triples.
For a fixed subset, the binary pattern in one permutation is uniform
among \(\binom{s}{w}\) possibilities. Put \(p=w/s\) and write
\(H\) for binary entropy. With at most \(\eta w\) mixed triples,
mark them, record their at most six patterns apiece, and specify
at most \(w/3\) all-one triples among the original \(s/3\) positions.
The number of possibilities is at most
\[
 2^{(s/3)H(3\eta p)+\eta w\log 6+(s/3)H(p)} .
\]
Square, divide by \(\binom{s}{w}^2\) and union over the
\(\binom{s}{w}\) subsets. The result is at most
\((s+1)2^{-sH(p)/4}\). Indeed
\(H(x)\le x\log(e/x)\), \(H(p)\ge p\log(1/p)\ge p\)
give \((2/3)H(3\eta p)+2\eta p\log6\le H(p)/12\).
Summing over \(w\ge32\log s\) gives \(o(1)\).

To ensure connectivity, view the elements as edges of a cubic
bipartite multigraph between triple owners. A disconnected union
satisfying this bound has one component with all but \(O(\log s)\)
edges: otherwise either a component or a union of small components
has size in \([32\log s,s/2]\). Join two components by choosing
one non-bridge edge in each and exchanging their second endpoints.
Each component has a cycle by cubicity. At most \(O(\log s)\)
triples change in total. This proves the assertion. The same
partitions can be reused on each block. Even exhaustive search
and checking all subsets costs \(2^{O(s\log s)}\) and polynomial
space for constructing this family, below the target exponent.

### From expansion to fixed-sign rank

Let a cut split \(C\) clauses. Round the external bits of the cut to
the majority side in each block. The number \(E\) of changes
is at most \((C+O(q\log s))/\eta\). Call a unit bad if one of its
four clauses splits or one external bit was changed. There are at
most \(C+E\) bad units. In every other unit all six vertices had
the same cut color by connectivity, and its two blocks have
the same majority color. If a fraction \(p\) of blocks have color
one, the number of units joining unlike majorities is exactly
\(2p(1-p)G\). Moreover the fraction of cut variables of color one
differs from \(p\) by at most \((C+E)/G\), by assigning every
unit the color of its source. If \(C+E<G/12\), balance forces
\(1/4\le p\le3/4\), contradicting \(2p(1-p)G\le C+E\).
Thus \(C=\Omega(G)\), since \(q\log s=o(G)\). Connectivity
also follows directly from the right partitions and all ordered pairs.

For clarity, a large number of split clauses alone would not suffice
for a rank claim. Start all variables at one. Select a linear number
of split clauses such that the **units** they touch are disjoint,
and no external clause touches units of two different selections.
This greedy selection loses only a constant factor: a unit meets
at most six external clauses and four internal ones, each touching
at most three units. Discard units affected by sign changes and all
clauses touching them first if needed. For changed signs in the four
unit clauses hold external bits at one and choose a satisfying private
word. To see existence in full generality,
if both gates require private help there are three words meeting both
before at most two further deletions. Thus each fixed external
assignment has a completion.

For each selection use one row bit and one column bit from opposite
sides and fix the other variables locally as follows.

* For an external clause leave two opposite variables free and set
  the third to zero. Leave private bits at one. Other positive
  external clauses are satisfied or duplicate this triple.
* For the first gate \(a\vee b\vee x\), use an external variable
  opposite \(x\), set the other external variable to zero, \(c=1\)
  and \(yz=00\). Both choices of \(x\) are allowed.
* For \(c\vee y\vee z\) use \(c\) and an opposite private variable,
  and set the other private literal of this gate to zero. If varying
  \(y\) set \(x=0\), and if varying \(z\) set \(x=1\). Take \(a=b=1\).
* For a private clause leave opposite private bits free, fixing the
  third to its value in 001 and taking external bits one. Exactly
  one forbidden word remains.

Each restricted matrix is all ones except one zero, of determinant
\(\pm1\). In the gate cases at most two external variables of a unit
can be zero, so no other external clause interferes. The restrictions
therefore give a tensor product of invertible two by two matrices.
Reducing modulo two proves part 1 for every indicated precision.
This also handles \(o(M)\) changed units with other clauses unchanged.
\(\square\)

## 4. A second cancellation, even when every individual test fails

**Theorem 3.** There are connected cubic ternary formulas on \(9n\)
variables with an exponential fixed-sign assignment rank at **every**
balanced cut, whose exact count is a product of traces of two by two
matrices. Every constituent private triple has nonzero determinant.
The scalar algorithm takes polynomial time, also for arbitrary signs
of the residual clauses. A pair of private triples may be replaced
by any two local weights passing the joint test below.

**Construction.** For each index \(i\) use external bits \(a_i,b_i,c_i\)
and two disjoint private triples on these same three external bits.
Both triples forbid 000 and 011, and the gates are those of Section 1
except that the second triple uses \(\neg c_i\) in place of \(c_i\).
Use type 0 for the gates of the first triple and types 1,2 for its
private clauses. Use type 1 for the gates of the second triple and
types 0,2 for its private clauses. Complete the external bits by clauses
of type 2:
\[
           (a_i\vee b_{\pi(i)}\vee c_{\rho(i)}) .
\]
Here \(\pi,\rho\) are permutations. Every variable now has exactly
one occurrence of each type. There are \(9n\) clauses.

**Joint test and algorithm.** Each private sum is
\[
       U=\begin{pmatrix}6&5\\4&3\end{pmatrix},
       \qquad \det U=-2 .
\]
The two sums multiply **entrywise** on the same external assignment.
Their product is \(U_{A,B}U_{A,1-B}\), which is 30 for \(A=0\)
and 12 for \(A=1\), independently of \(c_i\). More generally for
positive two by two weights \(U,V\), after aligning their arguments
the joint product separates if and only if
\[
 \frac{U_{00}U_{11}}{U_{01}U_{10}}\,
 \frac{V_{00}V_{11}}{V_{01}V_{10}}=1 .
\]
This can be checked by cross multiplication, also valid for the
determinant test with zeros. It is essential to multiply before
summing the external variable. An arbitrary separated product leaves
a unary weight on \(c_i\) and a binary weight on \(a_i,b_i\).

Now \(c_{\rho(i)}\) occurs in only one residual clause. For the
displayed signs, summing it gives \(2-[a_i=b_{\pi(i)}=0]\).
The remaining graph is the union of two perfect matchings, with
parallel edges allowed. Put
\[
 P=\begin{pmatrix}12&30\\30&30\end{pmatrix},\qquad
 Q=\begin{pmatrix}1&2\\2&2\end{pmatrix}.
\]
Summing \(a_i\) gives the matrix \(P^{\mathsf T}Q\) between
\(b_i,b_{\pi(i)}\). The answer is
\[
             \prod_{C\ {\rm cycle\ of}\ \pi}
                     \operatorname{tr}((P^{\mathsf T}Q)^{|C|}).     \tag{3}
\]
The entire permutation \(\rho\) disappears. With varying signs or
weights, use the appropriate ordered product on each cycle. The
integer bit lengths are linear for fixed local weights. If \(k\)
pairs fail the joint test, fixing their \(c_i\)'s gives the same
cycle algorithm on each of \(2^k\) branches. Each affected residual
clause still gives a binary function. This last bound can also use
the source algorithm on the reduced graph as described below.

**Expansion.** Choose two independent uniform permutations. For a
fixed set of \(w\le n/2\) indices, each of the other two lists of
colors is an independent uniform string of weight \(w\). If at most
\(\eta w\) residual triples mix index colors, both strings differ
from the first in at most \(\eta w\) places. Union over the sets of
size \(w\) costs at most
\[
 \frac{\left(\sum_{j\le\eta w}\binom nj\right)^2}{\binom nw}
 \ \le\ (n+1)2^{2nH(\eta w/n)-nH(w/n)} .
\]
For \(\eta=1/1024\) the exponent is at most \(-nH(w/n)/2\).
The tail \(w\ge32\log n\) tends to zero after summation. The
probability of a nonempty invariant set of size \(w\le n/2\)
for both permutations is at most \(1/\binom nw\) after union,
whose sum tends to zero (bound the terms \(w\ge2\) by
\(1/\binom n2\)). Thus connected choices exist.

For a balanced variable cut splitting \(C\) clauses, all but at
most \(C\) of the nine-variable sets are monochromatic because
their eight internal clauses connect them. Round each set to the
color of \(a_i\). If \(C<n/12\), the smaller color has at least
\(n/4\) indices. At most \(C+3C\) residual clauses can now be
mixed, proving \(C=\Omega(n)\).

**Rank.** Apply the same greedy selection as in Section 3, this time
using nine-variable sets. All ones satisfies both private triples.
For a selected residual clause the positive restriction works as
before, since no other residual clause reuses an external variable.
In a selected first gate set the other external literal to zero and
fix \(yz=01\). In a selected second gate fix \(x=1\) and the other
private literal of that gate to zero, leaving \(c_i\) free with its
actual sign. For a split private clause choose \(x\) and an opposite
private variable, setting the third to zero. Only 000 is then
excluded by the private clauses. Take \(a_i=b_i=1\) and make the
selected triple's external \(c_i\) literal true. Hold the other
triple's private bits at one. In the first gate case take \(c_i=1\).
Each residual clause contains only one variable of each role, so
the possibly zero pair \(a_i,b_i\) cannot falsify it when \(c_i\)
and other sets stay at one. The same holds when only \(c_i\) varies.
The resulting invertible minors prove the claim. \(\square\)

### The same hard sign table on the polynomial-time family

**Corollary 3a.** The very same instances of Theorem 3, restricted
to an infinite sequence of sizes, admit the placement and all
balanced group lower bounds of shift-window, Theorem 14.

**Proof.** Rename old type 2 to type 0, and old 0 and 1 to types
1 and 2. Thus only the residual clauses and one private clause
per private triple are left clauses. Within a nine-variable set,
all right clauses are internal. Take \(g=r/2\),
\(n=g^2m2^{u^2}\), partition the sets evenly among the \(g\)
right groups, and keep each set entirely in its right group on
the column side. Classify each residual clause by the ordered
triple of right groups of its variables. From each class of size
\(d\), give each left group \(3\lfloor d/(3g)\rfloor\) clauses.
Put all leftovers in the first left group. Every right group's
external load at every left group is divisible by three: this
holds for the equal allocations, and the total external load at
one right group is \(3n/g\). There are fewer than \(3g^4\)
leftover clauses in all, so each ordered pair has external load
at most \(3n/g^2+9g^4<9n/g^2\) for large \(u\).

Each right group has exactly \(2n/g\) private triples. Assign
their left clauses to fill every pair's deficit to \(9n/g^2\)
in steps of three. These targets are multiples of \(m\), so the
variables can be assigned to the seven-packet copies with identical
frequencies. No assignment changes a clause, a sign, a shared bit
or a permutation. The total copy count \(9n/m\) has logarithm
\(\Theta(u^2)\). The sign basis argument of shift-window now
applies verbatim for all permitted refinements. \(\square\)

This labeling works for **arbitrary** \(\pi,\rho\). In particular
the expansion proof does not condition a uniform permutation on any
balance event. The scalar formula (3) uses the original count at
zero. It does not assume a nodewise factorization of that sign table.

### Concentrated failures and long products

**Corollary 4.** For \(k\) failed joint tests in Theorem 3, placed
arbitrarily, the scalar exponent can be bounded by
\[
             O\big(\log n+k/\sqrt{\log(2+k)}\big)
\]
in polynomial space. This applies also to general bounded integer
local weights on the same external ports for the failing pairs.

**Proof.** Keep the matching of \(a_i,b_i\) factors and the matching
of \(a_i,b_{\pi(i)}\) factors. At a failed pair leave its \(c_i\)
wire from the first factor to its residual factor. At a successful
pair sum the unary weight with the residual factor. Thus the graph
is a union of cycles with exactly \(k\) extra wires, with distinct
endpoints on each side. Multiply out cycles having no marked endpoint,
and replace each path of unmarked vertices by its two by two product.
Absorb these matrices into adjacent marked factors, one end per path.
Only \(2k\) marked factors remain. Entries still have \(O(n)\) bits,
so choosing a digit at **each** factor could be too expensive.

Here is a general precision reduction for a network of \(O(k)\)
bounded-degree vertices with integer entries of at most \(D\) bits.
For \(k=0\) use (3). For each \(k\ge1\), the absolute sum is at
most \(2^{Ck(D+1)}\) for a suitable constant. To reconstruct it,
reduce every entry to its least nonnegative residue modulo \(j\)
for each \(2\le j\le J=\lceil 4Ck(D+1)+16\rceil\). Compute the
**integer** contraction of each such network and reduce the answer
modulo \(j\). Use the largest power of each prime up to \(J\)
among these moduli and reconstruct the signed sum. Their product
is \(\operatorname{lcm}(1,\ldots,J)\ge 2^J/(J+1)\):
each binomial coefficient in row \(J\) divides this lcm since
each power of a prime contributes at most one carry in the
factorial valuation difference. The largest coefficient is at
least the average. This step needs no odd-modulus contraction
theorem.

Repeat until \(D\le C_1\log(2+k)\) with a sufficiently large
constant. Above this threshold the next bit bound
\(\lceil\log(1+J)\rceil\) is at most \(D/2\), and is
\(O(\log(2+k)+\log(D+1))\). The sum of the logarithms of
branching factors is \(O(\log(2+k)+\log(D_{\rm initial}+1))\):
the first new bound dominates all subsequent ones by geometric
decay. Thus even for very long paths there are only polynomially
many terminal contractions in \(n\), with polynomial space.

Finally group the \(2k\) vertices arbitrarily in batches of
\(\lceil\sqrt k\rceil\). At most \(O(k)\) edges and degree
\(O(\sqrt k)\) remain. A batch entry takes \(2^{O(\sqrt k)}\)
time and \(O(\sqrt k\log(2+k))\) bits by direct internal
enumeration. Selecting one digit per batch costs only
\(O(\sqrt k\log(2+k))\) in the exponent. Subdivide all remaining
wires and apply the Boolean step of (2) at scale \(O(k)\).
This gives the claim, using direct enumeration for bounded \(k\).
\(\square\)

### A general test after local summation

**Proposition 5.** Consider any closed Boolean-wire network with
bounded arities and polynomial-bit integer entries. Permit exact local
sums over private indices on a polynomial-size list of subgraphs,
each with \(O(\log M)\) internal bits and bounded exposed arity.
Factors on identical exposed variables may be multiplied entrywise.
An index used by several factors denotes the same bit throughout.
Split off all desired rank-one flattenings and represent remaining
shared variables by bounded-degree equality trees. Remove scalars,
absorb unaries, contract paths of degree-two vertices and sum isolated
cycles. Let \(\xi\) be the sum of \(|E|-|V|+1\) over connected
components **with branching** after these steps. Then exact contraction
costs
\[
    {\rm poly}(M)\,2^{O(\xi/\sqrt{\log(2+\xi)})}
\]
in polynomial space. In particular \(\xi=O(M/(\log M)^{1/20})\)
is sufficient. The test can be used with any polynomial-time rule for
choosing the local sums. For a specified constant bound on the number
of original vertices per candidate one may enumerate them all.

**Proof.** Use integer row gcds to split rational rank-one tables,
testing zero tables separately. Perform these operations as a
contraction with no duplication of factors or bits being summed.
Polynomial bit length of intermediate entries follows, for example,
from the product of the maximum absolute entries (each rounded up
to at least one) times two per summed bit. An integral rank-one split
preserves that product bound since all pairs of factor arguments
occur. Fixed arity permits direct minor tests. The remaining
multigraph has minimum degree at least three, counting loops twice.
In a component with \(v\) vertices and \(e\) edges,
\(3v\le2e\), hence \(v\le2(e-v)\) and \(e\le3(e-v)\).
Apply the precision reduction and batch argument of Corollary 4
with \(O(\xi)\) vertices and wires. Self-loops can be summed in
their vertex. The estimate uses a single call bound on the union.
\(\square\)

For instance, in Theorem 3 the network before the joint product
has linearly many residual connections even if *every single*
private sum has rank two. After the product, \(\xi=0\). No
assumption on the length of a cycle, the separation between defects,
or the precision of a long matrix product is required. The missing
general step is a reduction of \(\xi\), or a faster contraction of
the surviving core, when there are no such local decompositions.

### A local obstruction, independent of signs

**Proposition 6.** Take a connected tree of cubic equality and signed
ternary clause tensors, with all unused half-edges exposed separately.
After summing its internal wires the resulting boundary tensor has
rank at least two across every nontrivial partition of its exposed
indices, even over the two-element field.

**Proof.** Each single-leg flattening has row rank two. For a clause
the rows are the all-ones vector and the same vector with one zero,
up to order. We need more than linear span, since a branch can
have exposed wires on both sides of the cut.

Choose one exposed wire on either side of the proposed cut and
follow their unique path. At an equality vertex contract the third
leg with \((1,1)\). At a clause vertex select its third literal's
failure value. These choices can be realized simultaneously by the
following recursion because off-path branches are disjoint.
The path product is invertible, having only identity and single-zero
two by two factors.

For equality transmit an arbitrary target vector by taking that
vector and \((1,1)\) as inputs. For a clause first select the
failure value of one input. The other input is then mapped by an
invertible single-zero matrix, so choose its inverse image of the
desired target. Induction realizes *every* vector by a product of
individual leaf vectors. Thus the path contraction consists of
separate linear projections on the two sides, and its invertibility
proves the claim. \(\square\)

In particular, on an incidence graph of girth greater than \(h\),
no connected patch on at most \(h\) original vertices admits such
a split while retaining all external wires independently. The
paired construction uses short cycles essentially. This pinpoints
the limit of the literal local test and suggests keeping constraints
on the boundary from the *rest* of the network in the next reduction.

**A quantitative version over the rationals.** If the minimum number of edges separating
the two colors of leaves in this tree is \(p\), the boundary rank is
at least \(2^{\lceil p/4096\rceil}\) and at most \(2^p\). Include leaf
edges as possible cuts. There are \(p\) edge-disjoint paths between
opposite colors by integral unit-capacity flow (cancel opposite flows).
They are vertex-disjoint since every internal vertex is cubic.

The upper bound follows by fixing the cut wires. Here is a direct
packing proof for the lower bound. Root the original tree at a
boundary leaf. Associate each path to its highest vertex. Process
subtrees bottom up, accumulating such vertices until a rooted piece
contains at least 512 of them. Detach that piece, charging all
the accumulated marks in it, and continue. Each piece has at most
1023 marks by binary branching. Each marked path having its highest
vertex in the piece but leaving through a previously detached
child costs one child attachment. Over the whole tree these costs
sum to at most the number of detachments.

Let \(d\) be the number of detached pieces. Leave the final residual
piece unused. At least \(2d/3\) detached pieces have at most two
child attachments, since there are at most \(d\) child attachments
in total. Such a piece has at most three incident cut wires and
at least 510 fully contained paths. For \(p\ge1024\),
\(d\ge(p-511)/1023\), so the number of such pieces is at least
\(p/4096\). For smaller positive \(p\) use Proposition 6.

In a chosen piece take the minimal connecting subtree of its cut
wire ends, including their artificial degree-one endpoints. For
one wire use just its endpoint. Call this the spine. It has at
most one degree-three vertex. Each fully contained path meets it
in an interval or misses it. Pick a path avoiding the balls of
radius six about all cut ends and the spine branch point if
present. This works by a slightly sharper count: each leaf ball
has at most 64 vertices, and the cubic ball at the branch point
has at most 190, for at most 382 in all. Paths are vertex-disjoint.

We will sever a corridor of length two by product projections in
its side branches, leaving a nonnegative message at the far end
and a strictly positive vector towards the chosen path. The tensors
alternate between equality and clauses along the corridor. At a
clause, using the failure input gives an invertible matrix with
three ones, and the success input gives the all-ones matrix. At
an equality one can use any diagonal. In particular the all-ones
matrix at a clause, and identity at any nearer equality, suffice
to give a positive vector near the path, with both entries
positive at the other end as well. All side inputs can be
implemented by the product projection of Proposition 6.

If the path meets the spine, use such a corridor on each outgoing
spine segment. If the path misses it, follow the unique route to
its closest spine point. With at least two intervening vertices, sever
this route. Otherwise the closest point is far enough from each
branch point and cut end to sever both outgoing spine segments.
Use all-ones vectors on remaining free side inputs between this
point and the path. All messages into the path are strictly
positive. Unused branches and the exterior contribute a positive
scalar: the unprojected tree fragments with positive boundary
weights have positive contractions, by leaf elimination.

At each path vertex a positive side vector gives an invertible
matrix. For equality this is diagonal. For a clause with success
and failure weights \(s,f>0\) the determinant up to sign is
\(f(s+f)\). The retained paths now really are separated by the
rank-one corridors. Their product gives the stated rank lower
bound. This last argument uses positivity over the rationals,
unlike the single-path proof. \(\square\)

## 5. What survives at a Cauchy node

Keep the three private variables of (1) as one separate seven-packet
copy at \(L=16,H=8\) in the placement of shift-window, Theorem 12
and Corollary 13. Keep \(A,B\) as boundary failure flags on the
external **row outputs**. The three independent column lists
\(X,Y,Z\) have length three. Let \(g(X)\) use rows and columns
0,1,2 of \(W(T)\), and \(l(X)\) use the isolated slot 0 for \(x\)
and the pair 0,9 for \(y,z\). With
\(p_f(g)=\prod_i l_{f_i}(g_i)\), \(l_0(v)=1-v,l_1(v)=v\),
the exact matrix is the sum over the 512 column assignments of
\[
 \prod_i\big[g_i(X)g_i(Y)g_i(Z)
       +(1-g_i(X))(1-g_i(Y))(1-g_i(Z))\big]
 (1-p_{001}(g(Y)))(1-p_{110}(g(Z)))
 (1-A(1-l_x(X)))(1-B(1-l_y(X))(1-l_z(X))).
\]
The [exact rational computation](../results/hidden_sum.json) gives
Smith valuations \((0,\infty)\) at zero, \((3,\infty)\) at one,
and \((3,12)\) at 33. In the last case the matrix modulo \(2^{16}\)
is
\[
             \begin{pmatrix}34136&51168\\51328&35328\end{pmatrix}.
\]
Its determinant has valuation 15. Dividing the first row by its
common pivot in the fraction field to form the elimination multiplier
is integral at two, and the Schur complement has valuation 12.
The second direction first survives at precision 13. Thus (1)
must be used **before** this deformation for exact counting.

For \(b\) disjoint instances of this specific matrix with separately
indexed flags, the tensor product has \(\binom bj\) diagonal factors
of valuation \(3b+9j\) for \(0\le j\le b\), by tensoring the
invertible reductions. This quantifies exactly the cost of retaining
corrections at each precision before external restrictions. In
particular precision above \(12b\) retains them all. This experiment
tests one finite geometry. No extrapolation of these valuations to
growing packets is used in the theorems.

## Reproduction

Run `python -B experiments/hidden_sum.py` in the research directory. The
script compares the 224 sign tests with the classification, verifies
the three rational matrices, checks five 24-variable instances by
direct counting, private sums and common-wire enumeration, and
compares (3) for all 617 ordered permutation pairs on one through
four indices. For one and two indices the comparison enumerates all
assignment bits. For three and four it sums the individual nine-bit
sets first. The explicit local restrictions are checked on 572
nonconstant cuts (2,448 minors). Three additional permutation tests check group stocks
and a signed matrix trace tests reconstruction with overlapping
moduli. These are finite checks, separate from the Lean project.
