# Joint contraction with a common Cauchy parameter

Research note, 14 December 2026. The arguments here are mathematical
derivations with separate finite tests. They use the root deformation in
[the source snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
and the finite Newton convention in [the preceding note](joint-contraction.md).
All logarithms in complexity bounds have base two.

## 1. An exact second expansion

Write \(M\) for the real edge count, \(R=\log M\),
\(u,\log r=\Theta(\sqrt R)\), \(a=2u,\ L=2^a\). Assume the padded
packet and group loads of the preceding note. At a retained node \(t\),
write \(i=v_2(t),D=L/2^i,\alpha=2L,T=t+\alpha z\).
Use a single \(z\) throughout. Keep one weight variable \(s_e\) per
unordered group pair. Mark a crossing Newton term of degree \(b\)
by \(s_e^{b+1}\). Set
\[
 U_x=\sum_{y\ \mathrm{local}}W_{xy}(T)X_y,\qquad
 V_x=\sum_{\tau\ \mathrm{crossing}}\sum_{b<D/2}
 s_e^{b+1}\Delta^b W_{x,\tau}(0;T)
 \sum_{j\ \mathrm{real}}\binom jb X_{\tau,j}.
\]
Here the difference is in the column index of the complete tile,
including its unused positions. No padded bit is summed as a free bit.
All columns in \(V_x\) belong to a **single** other group. For a
monochromatic packet set \(V_x=0\). Each coefficient of \(V_x\)
is divisible by \(z\), since \(W(t)\) only uses the shift \(y=x+t\),
which is local. The \(b\)-th term also has the factor \(2^{b+1}\)
in the integral polynomial ring by the finite-difference denominator
formula in the preceding note.

Let \(c\) mark the number of rows selecting a crossing. For a row output
\(Y_x\), the identity
\[
 l_{Y_x}(U_x+cV_x)=l_{Y_x}(U_x)+c(2Y_x-1)V_x
\]
requires just one shared bit between the two groups. For a set \(S\) of
selected rows, let \(G_g(S)\) be the sum over all bits of group \(g\)
with its original tensors, the local factor for each of its unselected
rows, the sign for each of its selected rows and \(V_x\) for each selected
row **sourced** at \(g\). Then the marked contraction is exactly
\[
 \mathcal F(z,\mathbf s,c)=\sum_S c^{|S|}\prod_g G_g(S).
 \tag{1}
\]
The same coefficient of \(c^k\mathbf s^{\mathbf w}\) is obtained by
summing all Newton words with that profile and total exponent \(k\).
This follows by expansion before summing any bits. It includes repeated
use of a mode, reuse of a column bit and all signs. In particular
\([z^d c^k]\mathcal F=0\) for \(k>d\). Row selection is generally
different from selecting the support of a word.

## 2. Time for a range of dense layers

Put \(N=M/\sqrt u\) and \(K_0=\lfloor M/(R^{3/10}\log R)\rfloor\).
For **arbitrary** wiring satisfying the load conditions, all profiles
together restricted to \(k\le K_0\) can be contracted in polynomial
space and time
\[
 2^{O(M/R^{11/20})}=2^{O(N/(\log r)^{3/5})}.
 \tag{2}
\]
This includes the entire jet through order \(K_0\), and the indicated
part of every higher order. It also works for a fixed profile.

Indeed fix \(k_e\) on each unordered pair with \(m_e\) eligible real
rows. Use a subset rank in
\(\lceil\log\binom{m_e}{k_e}\rceil\) bits with invalid strings rejected.
The total number \(B\) of shared bits satisfies
\[
 B\le r^2+\log\binom M k\le r^2+k\log(e_{\rm nat}M/k)
      =O(M/R^{3/10})
\]
with zero entropy for \(k=0\). Here \(e_{\rm nat}\) is Euler's number.
The first inequality follows by counting the chosen subsets among all
size-\(k\) subsets. Each group has degree \(O(r+M/r)\) because it can
receive at most its own rows and the opposite rows in its incident
packets, bounded using padded loads. Split the weight on each pair into
its two sourced weights and the Taylor degree into \(r\) nonnegative
summands. All these choices, including profiles, cost \(2^{O(r^2\log M)}\).
For fixed choices a group entry uses enumeration of its \(O(M/r)\)
bits and ordinary coefficient arithmetic. For a fixed bit assignment take
weight coefficients separately for the products of \(V_x\) on each pair,
then multiply the remaining univariate polynomials in \(z\). There is no
need for a table indexed by all weights. The polynomial degrees are
polynomial in \(M\). Both extraction and truncation are integral.

Use the digit reduction and inner solver proved in the preceding note
with scale \(N'=C M/R^{3/10}\), \(v=\lfloor(\log r)/4096\rfloor\).
The bit-network edge count is \(2B\), its precision is \(B+1\), and
the maximum degree is \(O(N'R^{3/10}/r+r)\), hence at most
\(N'/\sqrt r\) for sufficiently large parameters. The inner packing
slack and precision argument there apply unchanged. The resulting
exponent \(O(N'/\sqrt v + M/r+r^2\log M)\) gives (2).
For the sum over profiles at \(c=1\) one may also set all \(s_e=1\)
at once. Terms of weight at least the working precision \(P\) vanish
coefficientwise modulo \(2^P\).

This bound is a truncation in **crossing count**, independent of
the distribution of weight. The prescribed Hermite multiplicity at odd
nodes is \(\lceil3M/u\rceil u\ge3M\). Thus low jets alone do not supply
the full data required by the source algorithm.

## 3. A surviving layer beyond both tests

There are legal padded SAT packings with complete uniform real label
stock, and an odd retained node, having all the following properties.

* A single profile is uniform on the complete graph of groups with
  \(w_e=\Theta(q_e L^2/u)\), where \(q_e\) counts tiles in both directions.
  It contains \(2^{\Omega(N)}\) different Newton words with the **same**
  crossing count \(k_*=\Theta(N)\).
* In the required common jet, the coefficient of order \(d_*=\Theta(N)\)
  survives modulo \(2^P\) for each of these words, for the whole profile
  at \(k_*\), for the whole profile summed over all counts, and for the
  full contraction summed over all profiles and counts.
* Even just the part with \(k>K_0\), summed over all weights and counts
  in that range, survives at that order. Thus replacing the omitted part
  by zero would give incorrect jet data.

These statements concern the input to Hermite reconstruction. The example
itself admits efficient direct contraction, as described below.

### Construction and exact inventory

Take \(u\ge16\) integral, \(r=2^u,\ a=2u,\ L=2^a\), and choose
\[
 h=4\left\lfloor L/(128\sqrt u)\right\rfloor,\quad n=2h,\quad
 t=n+1,\quad
 J=\left\lceil\frac{2^{64u^2}}{2(L+n)r^{2a}}\right\rceil,\quad
 B_0=Jr^{2a},\quad M=2(L+n)B_0 .
\]
Then \(t<L\) is odd, \(R=64u^2+o(1)\), and the root packing
inequalities hold, even with maximum degree bound \(\lceil M^{9/10}\rceil\).
For **every** ordered pair of full labels \(A,B\in[r]^a\) take \(J\)
bundles. In a bundle use four packets. In each, slot \(j\) exchanges
the two labels in precisely the coordinates with bit one in \(j\).
The first two packets use slots \(0,\ldots,n-1\), the last two use
all \(L\) slots. Pair corresponding real slots within each pair by one
Eq2 column. Make the first packet positive unit clauses, the third
negative unit clauses and the two companions unary variable rows
\((1,1)\). Each variable occurs once. This is the subdivided CNF
construction with \(M/2\) variables and \(M/2\) clauses. In particular,
at the original point its count is one.

For any slot, the exchange is a permutation of all ordered pairs.
Thus every full real pair has multiplicity \(2(L+n)J\), the collision
potential is zero, and the padded multiplicity is \(4LJ\) per pair.
Each group has \(M/r\) real ports per side per coordinate. The padded
mass is \(4LB_0<2M\). This uses the freedom in the three conclusions
of the packing lemma, with common padding **larger than** rounding the
maximum real load to the next multiple of \(L\) in its proof. The example
does not prescribe what a specific minimal-padding implementation produces.
All packets have complete orientations, including the empty slots.
For a fixed unordered distinct first-symbol pair the bundle count is
\(b_e=2Jr^{2a-2}\) and \(q_e=8b_e\).

### The first possible coefficient

Let \(c_t=\mathcal C'(t)/\mathcal C'(0)\), a two-adic unit by the grid
property. The unary companions disappear exactly by \(l_0+l_1=1\).
The shared bits on the remaining packets are independently summed once.
For the full negative packet the constant term is
\[
 2^t(2-c_t)^{L-t}.
\]
Indeed there are \(L-t\) disjoint shifted columns and the remaining
\(t\) are free. This factor has valuation \(t\) and contains no crossing.
For the short positive packet every row has zero constant term,
because \(t>n-1\). Its linear kernel is
\[
 [z]W_{xy}(t+2Lz)=\frac{2L c_t}{t+x-y},\qquad 0\le x,y<n.
\]
This also gives the needed Newton differences. Degrees \(b\ge h\)
have identically zero source form on the real prefix of each parity
tile. Lower degrees use only that prefix when taking differences.
Consequently order \(d_*=nB_0\) forces **every** positive row to use
its linear term and every negative row its constant term, even after
marking. It lies below \(q_t=\lceil3M/u\rceil u\).

Write \(H=\operatorname{lcm}(1,\ldots,4h)\). Factor \(2Lc_t/H\)
out of each positive row. The remaining kernel is the positive integer
\(H/(t+x-y)\). Every required forward difference on a crossing tile
is strictly positive, since the \(b\)-th difference is
\[
 \frac{H\,2^b b!}{\prod_{j=0}^{b}(t+x-y_0-2j)}.
\]
Integrality follows from the difference definition. Local coefficients
are positive too. Thus at this order the entire marked contraction, after
removing the common scalar
\[
 (2Lc_t/H)^{nB_0}\big[2^t(2-c_t)^{L-t}\big]^{B_0},
\]
has nonnegative integer coefficients. This is a statement after the
sum over the two ends of every shared column. It uses one and the same
Taylor parameter in all packets.

### Many words inside a single profile

In each bichromatic short clause packet, for each of its two parity
tiles take one exponent-one degree from each pair
\((2j,2j+1)\), \(0\le j<h/2\), with exactly \(h/4\) upper choices.
All other exponents are zero. With all real bits one, the selected
forms are strictly positive and the \(h/2\) selected terms can be
assigned to different target rows of that parity. Use local terms on
the other rows. Monochromatic short packets also have positive local terms.
Every selected word therefore contributes. With \(B_1=(1-1/r)B_0\),
\[
 k_*=hB_1,\qquad
 w_e=2b_e\big((h/2)^2+h/4\big),\qquad
 \#\mathrm{words}=\binom{h/2}{h/4}^{2B_1}.
\]
The central binomial coefficient is at least \(2^{h/2}/(h/2+1)\).
Thus the logarithm is \(\Theta(N)\). The total weight is \(O(B_0h^2)\)
and below \(P\). Both \(k_*\) and \(d_*\) dominate \(K_0\) eventually.
The previous block test fails since its \(A(S)\) is comparable to the
fraction of pairs in \(S\). In particular vanishing crossing fraction
forces one block to contain \(1-o(1)\) of the groups.

### Working precision, including the sum over all profiles

For any nonempty selection of the terms with positive integer contribution,
the integer sum is bounded above by
\[
 \left[2^n(nH)^n\right]^{B_0}.
\]
Set all marks to one and reconstruct the ordinary kernel to see this.
Each row is at most \(nH\) and each short packet has \(2^n\) bit
assignments. For \(m\ge1\), the quotient of the lcm through \(2m\)
by the lcm through \(m\) divides \(\binom{2m}m\): each new prime power
in \((m,2m]\) gives a carry, and there is at most one per prime.
Iterating to the next dyadic size gives \(\log H\le16h\).
Hence the valuation including the common scalar is at most
\[
 B_0\left[t+n(a+1)+n+n\log n+16nh\right]
 \ \le\ 64 B_0 h^2
 \ <\ 24 ML/u\ \le P .
\]
Here \(h\ge a+2,\ \log n\le h,\ h\le L/(32\sqrt u)\) for
\(u\ge16\); for example \(4^u/(128\sqrt u)\) grows by a factor
greater than two at each increment of \(u\). The same estimate holds
for each selected word and for **any** larger sub-sum containing it.
In particular the complete \(k>K_0\) tail, including every profile,
survives. Discarding weights at least \(P\) has no effect modulo \(2^P\).
The prefix through \(d_*-1\) vanishes, so division by the unit series
\(E_t(t+2Lz)\) also preserves this coefficient.

At a common evaluation point one may additionally obtain simultaneous
survival of a constant fraction of the selected words and of the stated
aggregate polynomials. Each nonzero polynomial above has degree at most
\(M(2L-1)\). Divide by its minimum coefficient power of two before
reducing modulo two. At a uniform binary-coordinate lift the probability
of zero modulo \(2^P\) is at most \(M(2L-1)/2^{4\lceil\log M\rceil}\)
by the field root bound. Apply the union bound to the constant number
of aggregates and Markov's inequality to the fraction of lost words.
This proves existence among the available lifts, independent of the
number of words. It makes no assertion about a particular predetermined
list of interpolation samples.

## 4. Contracting all orders when few physical ports leave packet clusters

There is a separate sufficient condition for (2) that allows the full
jet and dense profiles at any crossing count. Partition the packets
into clusters of at most \(M^{4/5}\) real edges each. Charge the ports
of every original vertex meeting several clusters, counting both types
of vertices. Suppose their total \(b\) is \(O(M/R^{1/20})\). The
partition is supplied, or obtained within the time bound. The condition
concerns the physical wiring, with no condition on the graph of group
pairs. It can also be used after summing out unary rows.

Keep each split vertex, attach its ports by separate Boolean edges to
their clusters, and contract all other original vertices into the cluster
tensors. The resulting bipartite network has \(b\) edges. To obtain a
fixed weight profile and Taylor order, allocate a weight to each packet,
zero for monochromatic ones, and one Taylor order per cluster. Check
pair totals, and if desired allocate crossing counts per packet too.
Use nonempty clusters only. There are \(O(M/L)\) packets and clusters,
so the logarithm of the number of allocations is \(O((M/L)\log M)\).
For an entry, fix the external ports and sum the other bits inside
that cluster. Equation (1) can be summed *inside each packet* for
each assignment by multiplying \(l_{Y_x}(U_x+cV_x)\) and extracting
its local weight and count. Combine the Taylor coefficients by ordinary
convolution. This costs \(2^{O(M^{4/5})}\) per queried entry with
polynomial space. All degrees and description lengths are polynomial.

For counting, apply the digit reduction to the cluster entries only,
at the same \(O((M/L)\log M)\) overhead. The original SAT vertices
left outside are Boolean. Now apply the source contraction theorem at
scale \(s'=\lceil C M/R^{1/20}\rceil\) covering \(b+1\) with large
enough \(C\). Maximum degree is at most \(2M^{4/5}+O(1)<(s')^{9/10}\);
query times fit the same threshold. This gives
\(O(s'/\sqrt{\log s'})=O(M/R^{11/20})\) in the exponent.
If only the scalar is wanted, all marks can simply be set to one.
In the example of Section 3 take one bundle per cluster. Here \(b=0\)
and no second call is necessary.

### Stronger version with every bichromatic packet split

In fact one can split **all** bichromatic packets into their two group
pieces first, without any restriction on crossing counts. Thus the
physical boundary test may be applied within the groups. Each cluster
may now contain at most \(M^{4/5}\) real ports. Use \(b\) for the
number of original ports at split original vertices in this new
partition. If \(b=O(M/R^{1/20})\), the conclusion holds for every
profile and all orders.

To prove this, allocate the total weight \(w_p\) on each packet before
contracting, accepting only \(\sum_p w_p<P\). Encode its actual
Newton exponent list in a single enumerative code shared by its two
pieces. If crossing counts are wanted, decode and check them locally.
The bound of the preceding note, now with individual packets in place
of group pairs, gives
\[
 B_{\rm packets}\le 3M/L+
 \frac{2\sqrt2}{\ln 2}\sqrt{(6M/D)P}=O(M/R^{1/4}).
\]
Each bit goes through an Eq2, so even charging all these bits twice
is within the edge budget. A single packet has only \(O(L)\) possible
modes, each used at most \(M\) times in a nonzero term. To ensure a
worst-case degree bound one can use the original unbounded weight
count: each exponent is at most \(P\), so at most \(O(L\log M)\)
bits per packet are needed. Each nonempty bichromatic piece has at
least one real port, and
\(O(M^{4/5} L\log M)<(s')^{9/10}\).
Empty packets may be dropped. For an entry, the targeting part extracts
the specified mode coefficient and the source part evaluates its
moments, using the same physical bits as before. This costs
\(2^{O(L\log M)}\) per piece and assignment, by enumerating row
choices. Taylor degrees can be combined within the cluster by convolution.
The previous argument therefore applies with the enlarged boundary.
One can directly search all partitions of the \(O(M/L)\) pieces.

This works even if **every** pair of groups communicates heavily.
For example, any wiring in which each group's graph on packet pieces
(join pieces meeting the same original vertex) breaks into components
of at most \(M^{4/5}\) ports after deleting original vertices of total
degree \(O(M/R^{1/20})\) satisfies this test. Deleted vertices are kept
as external Boolean tensors.

### Optional alternative for individual allocations

One can also split selected packets by row masks before clustering.
For each split packet allocate a crossing count \(k_p\), a weight on
each side and a Taylor degree per cluster. On a split packet with
\(m_p\) real rows the two pieces share
\(\lceil\log\binom{m_p}{k_p}\rceil\) bits by (1). Charge twice this
quantity by inserting Eq2 vertices. The same proof works if the sum
of this new cost and the remaining split-vertex charge is
\(O(M/R^{1/20})\), and each cluster contains at most \(M^{4/5}\)
real **ports**. The two pieces each contain \(m_p\) ports
when the packet is bichromatic, since every real slot contributes one at
each endpoint group. Invalid subset codes give zero entries. This
variant covers only the allocations passing the charge test. The cost
of searching through all ways of splitting packets and clustering
the pieces is still \(2^{O((M/L)\log M)}\). Fix one passing choice per
count allocation to avoid multiplicities. Counts may first be allocated
even on unsplit packets, using the local variable \(c\).

## 5. Uniform inventory alone cannot guarantee the cluster condition

First consider a fully occupied construction separating the structural
test from the packing axioms. Then we combine this wiring with Section 3.

Use the same \(r,a,L,u\), and now take
\(J=2^{60u^2-2u-1}\) copies **per side** of each ordered full-label
pair, one side with clause packets and one side with variable packets.
Thus \(M=2LJr^{2a}=2^{64u^2}\). Orient slots by exchanges as in
Section 3. For each ordered pair and each slot independently, match
the \(J\) clause copies to the \(J\) variable copies by a permutation
and insert Eq2 columns on the matched pairs. Each column has identical
full labels on its two ports. At each slot pair clause rows across
copies by a perfect matching, making binary clauses. Pair the variable
rows across copies by a perfect matching avoiding the transported
clause matching. For instance, list the forbidden pairs as
\((a_j,b_j)\) and use \((a_j,b_{j+1})\) cyclically. Use binary
equality on each such pair. All row labels agree where required, and
no clause has a repeated variable. Every full pair has multiplicity
\(2LJ\), exactly the minimum padded load. The size parameter of the
CNF is within a constant factor of \(M\).

Fix a bichromatic first coordinate and one parity of slots. The
corresponding group pieces have \(L/2\) column ports each and yield
a bipartite graph consisting of \(D_0=L/2\) independent perfect
matchings. There exist choices for which every pair of subsets
\(A',B'\) on its two sides of sizes \(x,y\le M^{4/5}\) has at most
\(D_0(x+y)/4\) internal edges. Indeed the assertion is automatic if
\(\min(x,y)\le(x+y)/4\). Otherwise set
\(s=x+y,\ j=\lceil D_0s/4\rceil\). For fixed sets the probability of
at least \(j\) hits is at most
\[
 2^{D_0 x}(y/J)^j.
\]
Choose the hitting ports, then use sampling without replacement in
each permutation. Since \(J\ge M^{9/10}\) for sufficiently large \(u\),
the bound is at most \(2^{D_0s}M^{-D_0s/40}\). Even multiplying by
\(M^{2s}\) choices of sets and summing over \(s\ge2\) gives less than
one. Use the same successful matching pattern at both parities and
for every ordered pair. This argument is existential and does not
require testing expansion as part of the algorithm.

Summing the internal-edge bound over the clusters of any proposed
partition counts at most \(D_0(2J)/4\) internal edges per such graph.
Thus at least half of its Eq2 columns are split. These graphs account
for a \(1-1/r\) fraction of all columns. It follows that
\(b\ge(1-1/r)M/2\) even before charging the row vertices. The same
argument applies when pieces are joined back into whole packets.
This obstruction uses actual shared ports, and is specific to retaining
packet pieces as units. There is no lower bound here on contraction
after further algebraic transformations.

### Simultaneous obstruction on one padded family

In Section 3 round \(J\) **up** to a multiple of eight. This leaves all
asymptotic estimates unchanged. Keep the short packets and replace
the full negative packets and their full companions as follows.
Use the expanding column permutations just proved, separately on the
full packets of each ordered pair. On each slot pair the \(J\) clause
copies into negative binary clauses. Use binary equality on a matching
of the variable copies, specified next. The row labels are identical in
each pair.

At order zero of the full background, the shifted rows at position
\(x<L-t\) use the bits at \(y=x+t\). The relevant variable pairing
transported back to the clause copies is therefore conjugated by the
column permutation at **\(y\)** rather than at \(x\). To ensure a
four-cycle count at this shift, choose the variable pairing at
\(x<L-t\) using the permutation at **\(x+t\)**. At the original point
we must still exclude a repeated variable in a clause. Here is a
simultaneous deterministic choice resolving both constraints:

* Fix any clause matching \(C_x\). Pull it across the permutation at
  \(x\) and back through the permutation at \(x+t\); call this forbidden
  matching \(D_x\) on the clause copies.
* On each block of four \(C_x\)-pairs, find a matching \(F_x\) giving
  a single alternating eight-cycle with \(C_x\) and avoiding \(D_x\).
  To see existence, take a uniformly random such cycle. Each edge
  between distinct pairs has probability \(1/6\) by symmetry. There
  are at most four forbidden edges inside the block, so their expected
  number used is at most \(2/3\). Enumeration of this constant-size
  block finds a choice. Transport \(F_x\) by the permutation at \(x+t\).
  At \(x\ge L-t\) use an ordinary alternating eight-cycle transported
  at \(x\).

At \(T=0\) no clause has a repeated variable. At \(T=t\), each active
block now gives, modulo two, exactly the number of independent sets of
the four-cycle, \(1+4+2=7\), because \(c_t\equiv1\pmod2\).
All rows with no column image are evaluated at input
zero, satisfying negative clauses and equality. The unused \(tJ\)
column bits give \(2^{tJ}\) per ordered label pair. The constant
background factor thus has valuation exactly \(tB_0\), the only
property of that factor used in the height proof. It is common to all
terms at order \(d_*\). The CNF has \(s=n_{\rm var}+m_{\rm clause}
=\Theta(M)\). The lower estimate \(P\ge24ML/u\) still applies.

### Connecting the live packets to the expanding background

One can further change the actual column wiring without affecting any
coefficient at the critical order. At **each** slot \(y<n\), interchange
the mates of a short clause port and a full clause port, simultaneously
for all \(J\) copies in a bundle type. Thus the short clauses now use
columns paired to full variable packets, and the full clauses use columns
paired to the unary companions. All endpoints connected by a column still
have the same full column label. No new repeated variable is possible:
the short clauses are unary, and at a modified full slot their two
variables are distinct singletons.

At \(z=0\) none of the full row forms uses any column with slot
\(y<n<t\). The short unary companion rows disappear identically.
In the first possible coefficient each short packet still sees one
independent bit per real slot, each formerly free full bit has a free
replacement, and the computation on \(y\ge t\) is unchanged. In
particular, the leading coefficient identity holds as a polynomial
in **all** crossing marks. When using the shifted matching rule for
an active full row \(x\), its image \(x+t\) is never a modified slot.

For the expansion proof discard the modified slots and use the
\((L-n)/2\) independent matchings per parity that remain. The same
union bound applies with this value of \(D_0\). The partial forbidden
matching on a block still has at most four edges. The permutation
at each modified slot pairing a short packet to a full variable packet
can itself be chosen independently. Applying the same union bound
with \(D_0=h\) shows that at least half the short-to-full columns
in each bichromatic parity graph must also be split by such clusters.
This additional statement uses \(h\to\infty\). In particular the
live packets cannot all be isolated from the background by a partition
retaining their shared columns internally.

Consequently on this same family the dense profile and the complete
high-count tail survive, while the physical boundary from just the
unmodified full slots is at least
\((1-1/r)M(L-n)/[2(L+n)]=\Omega(M)\). This uses the larger legal padding
of Section 3. The **leading** coefficient still factors after specializing
the shifted background. This is exactly why physical connectivity by
itself is an incomplete description of the scalar computation.

## 6. A window above a forced high order

There is a stronger positive consequence of using the common shift.
It applies even to the connected example of Section 5. At the node
under study designate some packets as exact and keep their whole
marked tensors. Suppose their product is divisible by \(z^f\)
**entrywise**, after allowed local eliminations. At every remaining
packet use \(W(t)\) as baseline. Consider the resulting factor graph
on physical port variables, including all the original vertices. In
baseline packets use an individual factor for each shifted row, coupling
at most one column to its row. For an exact packet keep one factor
containing all its ports. Assume these factors and variables can be
partitioned into components of size at most \(M^{4/5}\), measured in
ports and factor incidences, without cutting any incidences. Isolated
variables must be retained. One can also pin and enumerate
\(O(M/R^{11/20})\) interface bits before applying this hypothesis.

Then an entire window
\[
 f\le d\le f+\left\lfloor\frac{M}{R^{1/20}\log R}\right\rfloor
 \tag{3}
\]
is computable in the target time (2), for all crossing counts and
weight profiles. Intersect the window with the requested jet when
appropriate. The bound on its length is larger than \(N\) asymptotically.
When \(f=0\) no exact packets are required. For example, if the shift
uses \(O(M/R^{11/20})\) column bits, pin these bits first. For bounded
degree SAT, every remaining component then has bounded size, for
arbitrary wiring.

**Proof.** Put \(D_x=U_x+cV_x-(W(t)X)_x\) on the baseline packets.
Every coefficient is divisible by \(z\), including the local
corrections. This uses the marked Newton differences at zero shift
parameter, not a separate Taylor variable for each group. Expand each
baseline row as the sum of its shifted factor and \((2Y_x-1)D_x\).
At order \(f+j\) at most \(j\) rows can select a correction.
For one baseline packet and its selected rows \(S_p\), compute
\[
 \prod_{x\in S_p}D_x
   =\sum_{|A_p|\le |S_p|} H_p(S_p,A_p)\prod_{y\in A_p}X_y
       \pmod{X_y^2-X_y}.
\]
Keep port variables distinct before imposing original column tensors.
When \(A_p\) is specified, its coefficient can be computed by
inclusion-exclusion over subsets of \(A_p\) with other bits set to
zero. This takes \(2^{O(L)}\) time and polynomial space using ordinary
polynomial arithmetic, including \(z,c\) and the one weight marker
on that packet. This step sums *all* row-to-column choices with a
given union, even when several rows use the same bit.

Make two lists of batches. On the first side batch whole baseline
packets. On the other side batch whole components of the baseline
factor graph. Greedy packing into batches of capacity \(4M^{4/5}\)
gives \(O(M^{1/5})\) batches per side, as total incidence size is
\(O(M)\). For each pair of batches there are two fixed lists: the row
ports of its packets lying in its components and the analogous column
ports. The lists partition the eligible rows and columns respectively.
Encode the intersections of \(S=\bigcup S_p\) and \(A=\bigcup A_p\)
with these lists, by subset ranks at fixed sizes. The two endpoints
use *the same* codes. Enumerate all size vectors, requiring
\(|A|\le |S|\le j\). Invalid codes are rejected. This needs
\[
 O(M^{2/5})+2\log\binom Mj=O(M/R^{1/20})
\]
shared bits for \(j\) in (3), using monotonicity below \(M/2\).
This avoids paying \(\log L\) per correction or one wire per row.

The packet batches return products of \(H_p\), setting the entry to
zero if any local cardinality test fails. Component batches sum the
physical bits with the baseline factors replaced by \(2Y_x-1\) on
selected rows, multiplying by \(X_y\) at each selected column. Deleting
a shifted coupling does not join components. Pinned variables, if used,
are constants wherever they occur. Allocate weights and crossing counts
per packet and Taylor orders per batch. Exact packet factors can be
evaluated at a bit assignment using the ordinary local marked product.
All allocation and digit choices cost
\(2^{O((M/L+M^{2/5})\log M)}\). Entries take \(2^{O(M^{4/5})}\)
time and polynomial space, and the maximum degree is \(O(M^{4/5})\)
by the total length of a batch's lists. Apply the digit reduction
on both sides, then the contraction theorem at
\(s'=\lceil C M/R^{1/20}\rceil\). This proves (3).

**Application.** In the last example of Section 5 eliminate the unary
companion rows and sum the positive unit outputs, keeping every short
positive packet exact. These packets force \(f=d_*\) entrywise. All
columns incident to them are missed by the full shift, so each short
packet and its column mates are in a component of size \(O(L)\).
The remaining shifted graph decomposes into the eight-point blocks
described there, constant-size unmatched row pairs and unused columns.
Thus (3) computes even the surviving high-order band for that family.
This application uses the special wiring only to certify the baseline
component bound. In particular the lower bound on the original physical
boundary does not preclude this algorithm.

## 7. Tests and remaining question

Run from the research directory:

    python -B experiments/dense_common_cauchy.py
    python -B experiments/joint_row_masks.py
    python -B experiments/joint_shift_matching.py
    python -B experiments/joint_shift_window.py
    python -B experiments/joint_invisible_jets.py

The first script checks integer kernels at \(T=1+2L\) for \(L=2,4,8\).
It also checks the leading kernel by differentiation for \(L=16,32\)
and \(h=4\), verifies word sums versus weights and convolves two
oppositely oriented stocks per unordered group pair. These are small
first-coordinate tests with one representative per ordered first-symbol
pair. Complete-label inventory is checked separately at \((r,a)=(3,4),(2,5)\).
The second script uses four packets with 4, 4, 2, 2 real slots, six
shared bits and signed clauses. For \(t=1,-1,3\) it compares all
coefficients in \((z,s,c)\) modulo \(2^{96}\) from direct SAT evaluation
and two group sums. The nonzero counts are 2049, 2041, 2042. It separately
checks unmarked values against rational evaluation at \(z=0,1,3\).
The third script enumerates all 105 forbidden perfect matchings on
eight points and all 48 alternating cycles with a fixed matching.
There are at least 24 valid choices for each forbidden matching.
Every partial forbidden matching extends to a perfect matching.
The shifted block sum is checked on all 256 assignments for every
cycle both at scalar one and at \(c_9=-37145/91\) for \(L=16\).
The fourth script checks all 256 input/output assignments at each of
the three nodes on a four-slot packet. It verifies the complete
polynomials, inclusion-exclusion coefficients and order bounds. At each
node 78 of 148 nonzero row/support entries use strictly fewer column
ports than selected rows.
The fifth script checks every affine mask and every nonzero shift for
dyadic lengths 2 through 128, and both gadget truth tables in the
last construction below.
The JSON records in results contain source hashes.

The uncovered regime includes high crossing counts with both large
physical boundary and dense mode profiles, beyond the windows for
tractable shifted components. A nonzero jet does not imply
high scalar cost. Indeed the example above separates these two properties.
An argument using cancellation *between* Hermite nodes would also
have to incorporate their rational recovery multipliers. The estimates
here concern a common parameter within one node and do not establish
that further cancellation.

### Why simply redistributing the windows cannot suffice by degree alone

Even if the window algorithm worked with \(f=0\) at **every** nonzero
grid point, let \(q=1+\lfloor M/(R^{1/20}\log R)\rfloor=o(M)\).
The available \(q(2L-1)\) consecutive data are below \(M(2L-1)+1\).
More strongly, consider the polynomial
\[
 Q(T)=\left(\frac{\mathcal C(T)}{T\mathcal C'(0)}\right)^q
     = W_{00}(T)^q .
\]
It has permissible degree, is integral in every required local
coordinate by the same Cauchy integrality lemma, has zero given jets
even before reduction, and \(Q(0)=1\). Thus even integrality and
arbitrary working precision cannot resolve the ambiguity modulo two.

### Indistinguishable low jets on actual SAT instances

In fact the ambiguity can be realized by legal padded SAT instances
of identical size, labels and wiring. For each ordered full-label
pair take \(J\) copies of the following suite. Use all \(2L\) affine
functions \(b(x)=v\cdot x+\epsilon\) on the \(a\) slot bits over
\(\mathbb F_2\). For each function take a pair of packets with real
slots exactly where \(b(x)=1\). Give each such slot a positive unit
clause and its unary variable companion, with an Eq2 column as in
Section 3. One may drop entirely empty packets. The total real edge
count per suite is \(2L^2\) and the padded count is at most twice
this. Use the same slotwise orientation rule. Every ordered real
pair has the same load by the exchange permutation. Choose
\(J=\lceil 2^{64u^2}/(2L^2 r^{2a})\rceil\), so the earlier parameter
estimates hold.

For each nonzero \(t\) and fixed \(x\), if \(y=x+t\) is in range,
exactly \(L/2\) affine functions have \(b(x)=1,b(y)=0\), since
the evaluations at distinct points are independent fair bits.
If \(y\) is outside the packet, all \(L\) functions with \(b(x)=1\)
have a missed shift. Thus at least \(M/4\) positive clause rows
force a factor of \(z\) at **every** nonzero grid point. At retained
nodes the same holds coefficientwise with all weight and crossing
marks, because crossing coefficients have zero constant term and
the only possible local shift is absent. At the origin the count
is one.

For a pair with distinct original counts, append eight full packets
per ordered label pair, using the same orientations. At each slot take
fresh variables \(x,y\) and clauses \(x,y,(x\lor y)\). Use four
clause ports (one slot in each of the first four packets), four
variable ports paired by variable (remaining packets), and Eq2
columns joining corresponding clause and variable ports. The labels
agree. In one gadget in the second instance replace the binary clause
by \((\neg x\lor\neg y)\). No clauses repeat. The original counts are one and
zero, respectively, whereas both sets of jets vanish through order
\(M/4-1\) for the old \(M\). The added \(8Lr^{2a}=o(M)\) edges
preserve exact uniformity and all three packing conditions. The two
instances may use identical precision and interpolation schedules.

This rules out recovering the count from only those common low jets,
even across all nodes. It does not rule out preprocessing the formula,
asking for shifted windows, or using other information about the input.
