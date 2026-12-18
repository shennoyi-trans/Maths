# Exact cancellation in signed pair chains, including dense residual reads

This note evaluates a **single fixed signing**. The arbitrary return
permutation and the signs are input. We keep the two original pair
clauses of [Split pairs](split-pairs.md) but allow each of the third
literals to be negated separately, including inside a chain. There
is no average over clauses in the algorithm. For averaging identities
see [Literal slice](literal-slice.md).

## 1. Which chains stop transmitting a bit?

A pair has variables \(x_1,x_2\) and clauses
\(\neg x_1\lor x_2\lor a_1,\ \neg x_2\lor x_1\lor a_2\).
The \(a\)'s are signed literals of other variables. A chain has
\(\ell\ge2\) pairs. The next pair reads the preceding pair's
variables once each, in either order with arbitrary signs.
The \(2m\) last variables of \(m\) chains are assigned bijectively
to the first pairs' reads, with arbitrary signs. There are
\(n=2\sum_i\ell_i\) variables and as many clauses. Every variable
has three occurrences and all three variables at each clause are
distinct. Self-returns between ends of the same chain are legal.
Allow an indeterminate weight \(z\) per unequal pair.

In word order \(00,01,10,11\), output indexing rows, the truth
table after summing the clauses is
\[
 T=\begin{pmatrix}1&1&1&1\\0&z&0&z\\0&0&z&z\\1&1&1&1\end{pmatrix}.
\]
Let \(F_j\) pull a function back from pair output to the next read
by the inverse signed permutation, so on a point mass the bit pair
moves forward through that permutation. Number internal links from
the first pair. Call a link odd when exactly one sign is flipped.
Put \(R=T F_{\ell-1}T\cdots T F_1 T\).

**Theorem 1.** At every positive \(z\), the rank of \(R\) is one
if any of links \(1,\ldots,\ell-2\) is odd, and two otherwise.
The first case factors over the integers as polynomials in \(z\).
At the ordinary point \(z=1\) this is an exact dichotomy for
the matrix between the two incoming and the two outgoing bits.

**Proof.** Permuting the variable names within pairs absorbs swaps
into the boundary order and the sign choices. Work first without
swaps. In four-vector notation use
\[
 U=(2,z,z,2)^t,\quad J=(0,1,-1,0)^t,\quad
 E=(0,1,1,0)^t,\quad V=(2,2+z,2+z,2+2z)^t.
\]
Then \(T^2=(UV^t+z^2 JJ^t)/2\). A double flip fixes \(U\)
and negates \(J\). Also \(TU=(2+z)U,\ TJ=zJ\).
If the first link is even, the two-pair column space is
\(\langle U,J\rangle\), by multiplying (a double flip negates
the \(JJ^t\) term). For a single flip \(F\), \(TFJ\) is
\(\pm z E\) and \(TFU=(2+z)U\). For the **first** link odd,
directly \(TFT\) has common outside row \(V^t\) and common
inside row either \(z(1,1,1+z,1+z)\) or
\(z(1,1+z,1,1+z)\). These rows are independent for \(z>0\).
Hence the space after the first odd link is \(\langle U,E\rangle\).
For any signed permutation \(F'\), \(TF'E=U\) and \(TF'U=(2+z)U\).
Thus one more pair collapses the space to the line through \(U\),
which is preserved thereafter. The product is nonzero by positivity
of the all-equal option at every pair. In the collapse step write
the prior outside and inside rows as \(p,q\). Applying \(TF'\)
gives \(U(p+q)\) in outer-product notation, also for an odd
permutation of the word classes. This gives an integral factorization.
\(\square\)

For example with a flip of the low bit first and a straight second
link the three-pair answer at one is
\[
 \begin{pmatrix}
 6&8&10&12\\3&4&5&6\\3&4&5&6\\6&8&10&12
 \end{pmatrix}
   =(2,1,1,2)^t(3,4,5,6).
\]
Both two by two factors have nonzero determinant. Neither end can
discard the correlation between its two wires. In contrast an odd
link only at the last step preserves rank two. To check that
the derivation uses the full response, the first two-pair odd
example at one has rows \(V^t,(1,1,2,2),(1,1,2,2),V^t\),
not proportional rows.

## 2. A deterministic algorithm on the surviving connections

Make a vertex for each input end and each output end. Join them
by the actual return wires. This gives alternating cycles, allowing
double edges. Join the two ends of each rank-two chain by one extra
binary index, called a bond. Use a rank factorization of \(2R\)
with polynomial integer entries. Indeed the two middle rows agree
in the odd case, and otherwise the row sum of the two middle
rows is \(z\) times the outside row by the displayed spaces.
Use the common outside row and the middle-row difference in the
latter case. Multiply also rank-one tables by two, and divide the
whole integer sum by \(2^m\) after contraction. This convention
works in characteristic zero and allows reduction after division,
using \(m\) guard bits in binary arithmetic.

**Theorem 2.** Delete any specified \(b\) bonds temporarily and
suppose each remaining component contains at most \(w\) undeleted
bonds. Assume each component has \(O(b^{3/4}+1)\) deleted
incidences, or \(w=O(b^{3/4}+1)\). Then the full integer count, or its whole polynomial in
\(z\), can be evaluated in polynomial space in time
\[
  2^{O(w+\log(2+n)+b/\sqrt{\log(2+b)})}.                       \tag{1}
\]
A component can contain arbitrarily many return wires.

For a second version, deform only the \(2m\) return reads, after
contracting the internal links. With \(m=\Theta(n)\), use the
parameters of [Cycle pins](cycle-pins.md) with \(M=2m\),
\(R_0=\log_2 M,\ u=\lfloor\sqrt{R_0/64}\rfloor,\ r=2^u,\ a=2u,\ L=2^a\).
There is a deterministic legal packing for which the full common
shift polynomial also admits (1) with **an extra \(O(L)\) in
the exponent**, under the same hypotheses. With \(b=0\) the dense bound is
\(2^{O(L+w)}\operatorname{poly}(n)\). There is no precision or
Taylor order truncation.

**Proof at zero.** For any fixed values of bonds, the two-bit end
tables contract along the alternating cycles by two by two matrix
multiplication, summing each original bit once. Thus an isolated
component can sum its internal bonds in \(2^w\) times a polynomial.
If necessary under the second hypothesis, expose **all** the
undeleted bonds of each component
having more than \(b^{3/4}\) such incidences. There are
\(O(b^{1/4})\) heavy components. This adds \(O(b)\) bonds.
Split the resulting long cycles at intervals of
\(\lceil b^{3/4}\rceil\) exposed incidences, introducing
\(O(b^{1/4})\) extra exposed wire bits. This leaves parts of
boundary size \(O(b^{3/4})\). For bounded \(b\) just enumerate it.

Pack parts greedily into \(O(b^{1/4})\) bins of
\(O(b^{3/4})\) incidences, treating closed parts separately.
At any given boundary value, enumerate within-bin exposed bits
and multiply the separate component answers, sequentially.
The local time is \(2^{O(b^{3/4}+w)}\operatorname{poly}(n)\),
even with many components per bin. Apply the
[Boolean contraction](joint-contraction.md) on the \(O(b)\)
shared bits with scale a large constant times \(b\), as in
[Split pairs, Theorem 4](split-pairs.md). In detail, expand one
signed binary digit per bin and subdivide each shared bit by
equality. Work modulo each integer from 2 to a polynomial cutoff
so there are \(O(\log n)\) digit positions per bin. Observe
that \(b^{1/4}\log\log(4+n)\) is
\(O(\log(2+n)+b/\sqrt{\log(2+b)})\) by splitting at
\(b=\log^2(2+n)\). Use the small moduli throughout, increasing
the polynomial cutoff as necessary. Their lcm has sufficiently
many bits by the binomial argument of Split pairs, Theorem 3.
The digit predicates cost one local evaluation per call.
Reconstruct the scaled answer as a signed integer before dividing.
Interpolation at \(1,\ldots,n+1\) recovers the polynomial.

**Dense version.** Use the original external matching as real
slots. A real row reads the linear combination of the original
column bits in its packet with the common Cauchy weights of
[Cycle pins, (1)](cycle-pins.md), complementing the result for
a negative literal. Extend each two-bit input table separately
affinely in its two variables. This is exact already as a polynomial,
since each input literal occurs only once. No substitution is
made for the internal chain links. Input ends and output ends
are now the vertices for the packing, after the rank factorization.

Order each alternating cycle along consecutive edges. If divided
into parts by the preceding proof, leave each cut edge in a singleton
packet. For other edges use consecutive packets of length at most
\(L\). At an input end shared between two packets, use the exact
expansion
\[
        A(f,g)=A(f,0)(1-g)+A(f,1)g .
\]
Thus one index connects their two local functions, even when both
arguments are dense combinations. At an output end shared between
packets, sum over the two true column bits with their two by two
output table between the packets. Equivalently use
\(B(x,y)=\sum_j B(x,j)[j=y]\). A packet inside one path now
yields a two by two transfer by enumerating **one** column word,
using all its real entries in every row, with the two exposed
indices fixed. When concatenating paths and cycles within a
large part, carry the closing index of a split cycle along its
interval until its end. At any linear cut at most one cycle
is open, so this costs at most a four by four transfer. Sum all
endpoints at an internal join *inside* the packet enumeration.
A cycle wholly in one packet is summed there. A singleton cut
edge has a single original bit at the output and a scalar multiple
of that bit at the input. Use that bit as the exposed wire bit,
charging its row weight on the input side. Thus the closed cycle
calculation, or the calculation on a path with endpoints fixed,
costs \(2^{O(L)}\) times a polynomial per internal bond choice.

Here are details ensuring that packet sharing introduces no new
communication. First make the bins, keeping a separate bin for
closed components. Put \(s=\lceil\sqrt M\rceil\). In each bin
order the parts consecutively, and inside each part put its
paths and cycles in traversal order. The endpoints of cut edges
belong to their respective parts. Take consecutive segments of
at most \(s\) **vertices** and give each segment a common word
of \(a\) symbols. Make edges at segment boundaries singleton
packets, including a closing edge whenever a cycle is split
between segments. There are \(O(M/s+b^{1/4}+1)\) singleton
exceptions including the original cut edges. Within each segment
concatenate the remaining edges in the specified order and take
successive packets of \(L\), allowing a final short packet.
A cycle cut only by packet boundaries uses a trace. In particular
it may return to its first packet after many steps.

To handle a packet meeting several parts, **before** making
segments group consecutive small parts (at most \(L\) vertices
each) in each bin by next fit up to \(L\) vertices. Put them
first, with large parts afterwards. Give each small bundle its
own packet (at most one internal edge per vertex on average)
and keep bundles intact at segment boundaries, taking the
longest segment of length at most \(s\) that does so. Large
parts have their own packet sequences, with a fresh start per
part and segment. Thus no packet crosses between large parts
or bundles. All the internal bonds in a bundle together number
at most \(L\). For a large part use the path or cycle calculation
above. This costs an extra \(O(L)\) in the local exponent.

For clarity on slot volume, the small bundles number at most
twice their vertex count divided by \(L\), plus one per bin.
The number of large parts is at most their total vertex count
divided by \(L\). Segment boundaries cut only \(O(M/s+1+b^{1/4})\)
extra sequences. The total is at most
\(2M/L+O(M/s+b^{1/4}+1)\le3M/L\) packets for large \(m\).
Use least-loaded assignment by vertex count to the \(r^a\) words.
Each word has at most \(M/r^a+s\) vertices, hence at most
\(2M/r+2sr^{a-1}\le3M/r\) real ports of any symbol on either
shore, since \(r^a\le M^{1/32}\). Singleton slot bits specify
the orientations of differing symbols. All other packets are
diagonal. This checks the three packing conditions. The polynomial
degree in the common shift is at most \(M(2L-1)\). Use integer
evaluation points and clear the common row denominator before
the digit reduction. Its power and all evaluated bit lengths
are polynomial. Recover over the rationals and interpolate,
or specialize directly at zero. This proves (1) in both versions.
\(\square\)

In particular taking all surviving bonds as deleted gives \(w=0\).
Formula (1) reaches exponent \(O(n/(\log n)^{3/5})\) when
\(b=O(n/(\log n)^{1/10})\) and the other costs fit it.
The following example allows a linear number of surviving bonds.

## 3. A uniform estimate at positive density

Shrink each return cycle to a vertex, placing a potential edge
for each chain between its two ends. The degree equals cycle
length, counting loops twice. Suppose all return cycles have
length four. This multigraph can be any graph with two incoming
and two outgoing arrows per vertex. Indeed at each vertex connect
the two output ends and two input ends by all four incidences
of a square. There is no separator requirement before cancellation.

**Theorem 3.** Use four pairs per chain and independent fair
internal signs. Fix all swaps, external signs and return cycles
arbitrarily subject to the square condition. Let \(W\) be the
maximum surviving component bond count. For every \(k\ge1\),
\[
             \Pr(W>2k)\le 2m(243/256)^k.                     \tag{2}
\]
Thus with probability at least \(1-m^{-2}\) a deterministic
algorithm computes the exact answer at zero in polynomial time
and the dense polynomial in \(2^{O(L)}\operatorname{poly}(n)\)
time. At zero the expected running time is polynomial as well.
The algorithms are exact on every draw.

**Proof.** A bond remains precisely when the first two links
are even, independently with probability \(1/4\) per chain.
From a fixed vertex process the root, then discovered vertices,
testing only previously untested edges. Loops cannot discover
vertices. The root has at most four trials, every other vertex
at most three because one edge was used to discover it. Pad
missing trials with independent coins, including after termination.
To reach more than \(k\) vertices at least \(k\) successes among
\(3k+1\) trials are necessary. Markov applied to
\((3/2)^{\#\mathrm{successes}}\) gives
\[
      (9/8)^{3k+1}(2/3)^k=(9/8)(243/256)^k .
\]
At most \(2k\) edges lie on \(k\) vertices. Union bound over at
most \(m\) roots proves (2). Take
\(k=\lceil\log(2m^3)/\log(256/243)\rceil\) and apply Theorem 2
with \(b=0\). The total bond count has mean \(m/4\) and variance
\(3m/16\), so with probability at least \(1-12/m\) it lies
between \(m/8\) and \(3m/8\).

For the expectation at zero, treat each component separately and
use the proof of (1) with all its \(d\) bonds exposed. A component
has at most \(4(d+1)\) return wires. For a fixed root the tail of
\(d\) is exponentially decreasing independently of \(m\), while
the time multiplier \(2^{O(d/\sqrt{\log(2+d)})}\) is subexponential
in \(d\). Sum their product over \(d\) and then over roots.
\(\square\)

The sign assumption is essential to this estimate. With all
straight links positive every chain keeps a bond. The packing
is chosen after cancellation and deforms the return wires only.
The result leaves open the unrestricted common-shift problem,
in particular large components under a prescribed packet layout.

## 4. Keeping the tree, including the dense reads

There is a stronger deterministic parameter than component size.
Use the graph of return cycles with the surviving bonds only.
In each component choose a spanning tree. Write
\(c=|E|-|V|+\#\mathrm{components}\) for the total number of
non-tree bonds. The following also works for unbounded cycle lengths.

**Theorem 4.** At zero the complete answer has a polynomial-space
algorithm with time exponent
\[
          O\left(\log(2+n)+c/\sqrt{\log(2+c)}\right).           \tag{3}
\]
For the same residual deformation as Theorem 2 there is a legal
packing with exponent
\[
          O\left(\log(2+n)+L+c/\sqrt{\log(2+c)}\right).         \tag{4}
\]
In particular a giant tree component costs no extra exponent at all.
Both bounds also apply to the whole marked polynomial.
For \(c=O(n/(\log n)^{1/10})\) the exponent is
\(O(n/(\log n)^{3/5})\).

**Proof.** Expand each cycle vertex back to its alternating cycle.
Set aside one closing wire on each cycle, leaving a path. Include
the chosen tree bonds. This gives a forest on the \(M\) individual
ends, maximum degree three. Join the trees in a line using virtual
edges between leaves so the maximum degree is still three. These
edges carry a one-element index. Call the resulting tree \(D\).
The paths in \(D\) between the endpoints of the respective closing
wires are edge-disjoint. This is true even for two-edge cycles.

At zero use individual vertices as bags. For the dense version root
\(D\) at a leaf. In postorder, keep the still unassigned connected
residue at each vertex. As soon as its size reaches \(L/2\) take
it as a bag. At most two child residues enter a step, so each bag
has at most \(L\) vertices. Use a final bag for any root residue.
There is one additional stopping rule when \(0<c<L^{4/3}\).
In \(D\) mark the endpoints of the \(c\) non-tree bonds and
the branch vertices of the minimal subtree joining these endpoints.
There are at most \(4c\) such vertices. Finish a bag also when
it collects \(\lceil c^{3/4}\rceil\) marks. Then no bag has
more than \(2\lceil c^{3/4}\rceil\) marks. This adds at most
\(4c^{1/4}\le 4L^{1/3}\) bags. There are at most
\(2M/L+1+4L^{1/3}\) bags. Contract them in \(D\) to
obtain a tree. A closing wire crossing bags can travel on its path
in this tree, with at most **one** such extra index on each tree
edge. Indeed each tree edge represents a single old tree edge.
The ordinary edge between the bags has one index as well.
Thus each tree link carries at most two bits. A passing index
uses equality at intervening bags. Leave non-tree bonds direct.

Orient each return cycle cyclically and assign each real wire to
the bag containing its tail. This assigns exactly one slot per
vertex, regardless of whether that vertex is an input or an
output. For the packet calculation, insert a binary index between
each end and its incident wire. At an output end it transmits the
true column bit, at an input end it is the binary index of affine
interpolation. For a packet \(P\) with assigned wires, its weight
on output indices \(x\) and input indices \(y\) is
\[
       \prod_{j\in P} \big(y_j f_j(x)+(1-y_j)(1-f_j(x))\big),
\]
where \(f_j\) includes the sign of the read. Equivalently leave
the sign in the input table and use the unsigned row here.
Distributivity proves equality also when two arguments of a
single table are in different packets. Only one index is remote
per crossing wire. Each bag sees \(O(L)\) incidences and can be
evaluated in \(2^{O(L)}\operatorname{poly}(n)\) time and polynomial
space by simple enumeration. A local non-tree bond is summed
inside that calculation.

For the label condition, group neighbouring bags into connected
regions by the same postorder rule with threshold
\(s=\lceil\sqrt M\rceil\) **vertices**. The degree of a bag in
the tree is at most \(3L\), so each region has at most
\(L+3Ls\) vertices. Give the regions common words by least-loaded
assignment. Each word gets at most \(M/r^a+L+3Ls\) vertices.
As \(r^a(L+3Ls)=o(M)\), the load per symbol on each shore is
at most \(3M/r\). There are at most \(M/s\) region tree cuts,
and at most that many additional closing wires between regions.
Put these exceptional real wires into singleton packets with
the required orientation bits, leaving other wires of each bag
together in one packet. Each singleton is still evaluated in
its assigned bag. Non-tree bonds are internal indices of the
factored network, not deformed wires. Thus at most
\(2M/L+1+4L^{1/3}+2M/s\le 3M/L\) packets suffice. This construction
fixes the packing for every shift and degree.

Finally let \(q\le c\) be the number of remaining direct bonds.
Mark the bags incident with them. Contract hanging trees with
no marked bag by messages, retaining the at most four entries
on the parent link. Suppress unmarked degree-two paths by matrix
multiplication. If \(q=0\), just contract the tree. Otherwise
there are at most \(2q\) marked bags and at most \(2q\) additional
branch points in their minimal subtree. This leaves \(O(q)\)
shared bits including the direct bonds. All weights are computable
in polynomial space by the same local procedure, storing only
constant-length tree messages between bags. Their cleared bit
lengths are polynomial by expansion of the underlying sum.

At zero degrees are bounded. In the dense setting the largest
remaining degree is \(O(c^{3/4}+1)\). Indeed for
\(c\ge L^{4/3}\) this follows from the bag size. Otherwise
the direct incidences at a bag are bounded by its mark count.
Its incident tree links in the pruned tree are bounded by two
plus the number of original marked branch vertices in the bag:
the intersection with the original minimal subtree is connected
when nonempty, and summing degrees minus two proves the bound.
Suppressing paths cannot increase it. Bin and use the Boolean
solver exactly as in (1) with scale a constant times \(c\),
inserting a degree-two matrix vertex for each suppressed path
if needed. The local exponent is \(O(c^{3/4}+L)\). This proves
(3) and (4). \(\square\)

## 5. Reproducible checks

Run the following from the research directory with plain Python.

~~~powershell
python -B experiments/signed_chains.py
python -B experiments/signed_tree.py
~~~

The [first record](../results/signed_chains.json) checks all
14,040 signed chain matrices of lengths two to five at
\(z=1,2,5\), including swaps. It checks 728 of these also by
direct clause enumeration. There are 64 rational packet tests,
comparing whole joint sums against packet transfers. The integer
distributions for 24 square graphs on four vertices enumerate
all 256 bond subsets with their probabilities scaled by \(4^8\).
For [Literal slice](literal-slice.md) the independent-column
construction is tested on 2,040 cyclic edge subsets. Direct
Walsh transforms for 183 wirings give 30,528 frequencies,
2,240 candidate sets and 31,616 equal-sum cosets checked.

The [tree record](../results/signed_tree.json) compares the full
column sum and contraction on connected bags, with signs, mixed
cycles, two collapsed chains and three live tree bonds. There
are 36 values at three common shifts. The two-index bound is
attained on 102 messages. The first count at zero is 14,407,956.
These are small exact checks. The asymptotic Boolean solver,
large-scale packing guarantees and probability estimates are
mathematical arguments, outside the Lean width project.
