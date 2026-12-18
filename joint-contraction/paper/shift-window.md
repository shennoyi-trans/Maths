# Grouping by the shift beyond its valuation

This note uses the [two-sided Cauchy contraction](column-bridge.md)
and the [walk prediction argument](seed-radius.md). Logarithms
are binary unless marked otherwise. We keep one assignment of the
\(M\) physical incidences to slots, including both ends, in packets
of length \(L=2^a\), with at most \(cM\) slots in total. The grouping
of owners may change with **each shift**. Write \(R=\log M\),
\(r=2^b\) for the number of groups, \(i=v_2(t)<u\) and
\(D_i=L/2^i\). Throughout, the real group load on either side
is at most \(C M/r\) for a constant \(C\).

**Reading guide.** The main comparison is between Theorems 14
and 15. In one connected family, even after fully summing all
physical bits, *the table of answers as signs vary* has a sharp
communication exponent at every balanced group cut. A fixed
assignment of the signs can still be evaluated much faster.
Theorem 7 concerns a different question, sampling compatible
groupings across many shifts. These are mathematical derivations
with finite checks, separate from the Lean paper.

## 1. Direct cost and a finite graph test

Fix \(1\le k\le a-i\). At shift \(t\) impose locality only when
\[
               y-x\equiv t\pmod{2^{i+k}}.                    \tag{1}
\]
Rows and columns are in the same packet. No compatibility is
required between the group partitions used at different shifts.
In particular \(k=1\) is the former valuation test. At \(k>1\)
the \({2^{k-1}}\) odd residues of \(t/2^i\bmod 2^k\) give
different tests.

For each lower \(i\)-bit prefix, the residues in the next
\(k\) bits are permuted by \(z\mapsto z+t/2^i\bmod 2^k\).
Join all row owners of residue \(z\) to all column owners of
the translated residue if both sets are nonempty. This gives
the exact connected components forced by (1). For a sufficient
test, also join all owners on a nonempty side of an otherwise
empty bucket. Give each nonempty bucket weight equal to its
number of real ports plus \(D_i/2^k\). With the extra joins the
total weight is at most \((2+c)M\). If every component has
weight \(O(M/r)\), put components greedily into \(r\) groups,
always using the least loaded group. Then there are at most
\(O(2^k M/D_i)\) nonempty homogeneous pieces in total and
\(O(2^k M/(D_i r))\) per group, counting row and column
pieces separately.

**Proposition 1.** Under these piece bounds, the joint sum
at precision \(P=O(MD_i/u)\) uses
\[
             O(r^2+M\sqrt{2^k/u})
\]
shared bits. For \(a=2u,\ u,b=R^{\Theta(1)}=o(R)\) (meaning
both grow as positive powers below one), \(k=O(\log R)\),
the [second solver](joint-contraction.md) gives time exponent
\[
       O\left(r^2\log M+M/r+L\log M+
                        M\sqrt{2^k/(ub)}\right).              \tag{2}
\]

Indeed substitute \(h=2^{i+k}\) in the two-sided series. For
a crossing denominator \(s=T+x_0-y_0\) one has
\(v_2(s)\le i+k-1\). The numerator valuation at least \(a+1\)
and \(v_2(h/s)\ge1\) pay for \(1+d+e\) as before. The proof
of [column bridge, Theorem 3](column-bridge.md) applies without
any change to its joint substitution. The maximal degree is
\(O(r+M\sqrt{2^k/(ur)})\), using greedy packet assignment to
the extra vertices. Use the padded bit scale
\(\Theta(M\sqrt{2^k/u})\) with \(v=\lfloor b/4096\rfloor\).
If this scale exceeds a constant times \(M\), one may use
the same argument with the larger polynomial size bound.
The original deformation and precision schedule are unchanged.

In particular a constant number of extra bits fits the old
target parameters. If (2) is the intended certificate at the
\(11/20\) scale, require \(ub/2^k=\Omega(R^{11/10})\).

## 2. A test for changes of linear basis

Here we bound the number of mode words for **integral linear
separations** of the crossing kernel. Fix a shift and take
\(T=t+2L\), so \(A=\mathcal C(T)/\mathcal C'(0)\) has
\(v_2(A)=a+1\). Indeed every nonzero grid difference from
\(t\) has valuation at most \(a\) and retains its valuation
after displacement; the derivative valuations are constant.
The same proof works for a unit displacement multiplier.
Use \(H=2^{i+k}\) and \(m=L/H\). Inside each packet consider
the pairs of residue classes
\[
     x\equiv z,\qquad y\equiv z+t+H/2 \pmod H ,
             \quad 0\le z<H/2 .                              \tag{3}
\]
One may instead choose either lift of each residue \(z\bmod
H/2\), with the corresponding lift of \(y\). These are the
closest pairs at which (1) allows crossing. Different pairs in
the same packet have different residues modulo \(H/2\).

**Lemma 2.** From pair \(j\) in (3) choose \(n_j\) real rows
and \(n_j\) real columns. Suppose all selected rows are in one
set of groups and all selected columns outside that set. Let
\(C\) be their unmasked square crossing matrix with packet
zeros. With \(w=a+2-i-k\) and \(N=\sum_j n_j\),
\[
 v_2(\det C)=Nw+\sum_j\left(n_j(n_j-1)
       +\sum_{x<x'\ {\rm in}\ j}v_2((x'-x)/H)
       +\sum_{y<y'\ {\rm in}\ j}v_2((y'-y)/H)\right).          \tag{4}
\]

**Proof.** Work packetwise. The Cauchy determinant up to sign
is \(A^N\prod_{x<x'}(x'-x)\prod_{y<y'}(y'-y)/
\prod_{x,y}(T+x-y)\) within a packet, using its own size.
This identity follows by clearing denominators: the numerator
is alternating in each list, and its degree is exactly that of
the two Vandermondes. The scalar has absolute value one by
successive residues at matched poles. Between distinct pairs
the two denominator directions have the same valuations as the
row and column differences, all strictly below \(i+k-1\).
They cancel by equal multiplicities. Inside a pair all
denominators have valuation \(i+k-1\), while each difference
contributes \(i+k\) plus the residual valuation. Collecting
terms gives (4). \(\square\)

If each selected side has at least \(\delta m\) available
positions, one may choose \(n_j\le\delta m\) with the bracket
in (4) at most \((1+2/\delta)n_j(n_j-1)\). For a uniform
sample without replacement of two available indices the
mean valuation of their difference is at most \(2/\delta\):
for fixed first index at most \(m/2^l\) other indices are
congruent modulo \(2^l\), and the denominator is at least
\(\delta m/2\) whenever the available size is at least two.
Sum over \(l\ge1\) and apply averaging separately on each side.

**Proposition 3.** Suppose the right side of (4) is less
than \(P\). Every representation on this cut over the
two-adic integers (or their unramified extension) of the form
\[
              C=\sum_j 2^{w_j} f_j g_j^{\mathsf T}\pmod{2^P}
\]
with integral factors and nonnegative integer weights must
have \(N\) distinct terms of total weight less than \(P\).
Consequently enumeration of all mode exponent vectors by
the weight test alone admits at least \(2^N\) words even
with only zero-one exponents and total degree at most \(N\).

Lift the factors and use Cauchy–Binet. Each nonzero term in
the determinant expansion uses distinct indices and has the
corresponding total divisibility. If all their weight sums
were at least \(P\), the determinant would vanish modulo
\(2^P\). All subsets of a light set pass the weight test.
This is a limit on linear separation followed by this test;
coefficients may still cancel in a nonlinear or grouped sum.

## 3. A converse without a prescribed refinement depth

Instead of (3), test **aligned** pairs \(x\equiv z,\ y\equiv
z+t\bmod H\) at any chosen resolution \(H=2^{i+k}\).
For each such pair form the bipartite graph of real row and
column positions in *different* groups. Let \(\ell_z\) be its
maximum matching size, with the packet index implicit, and
write \(\epsilon=M^{-1}\sum_z\ell_z\). This measures distance
to locality (1) even when the assignment inside a tile is
arbitrary. A simple way to restore locality is to mark both
endpoints of each matching edge. Every remaining row and
column in the pair now agree across sides, by maximality.

**Theorem 4.** Take \(a=2u,\ i<u,\ k=O(\log u)\) and
\(P\ge MD_i/u\). For sufficiently large \(u\), if
\(\epsilon>0\) there is a group cut and a minor as in
Proposition 3 with
\[
   N\ge \frac{M}{64}
      \min\{\epsilon,\sqrt{\epsilon\,2^k/u}\}.                 \tag{5}
\]
No assumption on the number of pieces or the chosen grouping
algorithm is needed.

**Proof.** Independently color each group black or white.
Retain black-to-white matched edges. Some coloring retains
at least \(\epsilon M/4\) edges. Let the retained counts be
\(l_z\) and \(S=\sum_z l_z\), so \(\epsilon M/4\le S\le
\epsilon M\). Keep each retained edge independently with
probability \(\theta\), choosing its row and column together.

The cancellation in (4) still holds between pairs, now at
valuation below \(i+k\), because the residues translate
bijectively. Within one pair all denominators have valuation
at least \(i+k\), while row and column differences contribute
\(i+k\) plus their residual valuations. Thus the selected
determinant valuation is bounded by
\[
     w' N+Z,\qquad w'=a+1-i-k,
\]
where \(Z\) is the sum of the two residual difference sums
over all pairs. For any one retained row, the sum of those
valuations against other retained rows in its pair is
at most \(\sum_{j\ge1}m/2^j=m\), since the indices lie in
\([0,m)\). The same holds for columns. Counting unordered
pairs gives \({\mathbb E}Z\le \theta^2 m S\). This estimate
does not require uniform densities in the pairs.

Take \(\theta=\min\{1,\sqrt{P/(16mS)}\}\). Then
\({\mathbb E}Z\le P/16\), while \(w'M<P/4\) for large
\(u\) since \(D_i\ge2^u\). For \(\theta=1\) all the
retained edges work. Otherwise \(\theta S\ge P/(16m)
\ge M2^k/(16u)\), so the binomial count is at least
\(\theta S/2\) with probability greater than one half by
the variance bound. Markov's inequality gives a simultaneous
choice with \(Z<P/2\). Substituting \(m=D_i/2^k\) proves (5).
All matrices here are restrictions to a single cut; no terms
of the local kernel occur. \(\square\)

**Corollary 5.** Suppose an integral linear separation of the
crossing kernel on all groups admits at most \(2^{K M/\sqrt u}\)
zero-one words by its weight test, for fixed \(K>0\). Then for
every resolution as above,
\[
     \epsilon\le \max\{64K/\sqrt u,\ (64K)^2 2^{-k}\}.          \tag{6}
\]
This applies also to a direct sum of group-to-group separations:
restrict each rank-one summand to the chosen cut. In particular
at \(k=\lceil\log u\rceil\), only \(O(M/\sqrt u)\) positions
need to be marked on either side. The restriction concerns the
global linear test. The joint substitution (6) of
[column bridge](column-bridge.md) has an internal vertex, so
one must track separately what happens for that interface.

## 4. The same obstruction after the internal signed sum

For an integral matrix \(C\) define
\[
     {\cal S}_N(C)_{\beta,\gamma}=
      [z^\gamma]\prod_j ((Cz)_j)^{\beta_j},
       \qquad |\beta|,|\gamma|\le N .
\]
This includes all repeated indices, with their actual multiplicities.
The coefficient ring is a discrete valuation ring with uniformizer
two, reduced modulo \(2^P\) where indicated. Matrices may be
rectangular. Ordinary polynomial substitution gives
\({\cal S}_N(CD)={\cal S}_N(C){\cal S}_N(D)\), with no division
by factorials.

**Theorem 6.** Suppose the crossing restriction in Theorem 4
has the indicated \(N\)-square minor of determinant valuation
below \(P\). For any integral factorization of that crossing
restriction as \(F K G\bmod 2^P\), the substitution matrix
\({\cal S}_N(K)\) modulo \(2^P\) has minimum intermediate
factorization dimension at least \(2^N\). In particular at
least \(2^N\) different **row words** and at least \(2^N\)
different **column words** have nonzero entries even after
all signed routing choices within the substitution are added.

**Proof.** Absorb the row and column projections into the outer
factors to obtain the minor \(C_0\). Over the valuation ring
reduce \(C_0\) to diagonal entries \(2^{s_j}\) by invertible
operations: pivot on a nonzero entry of least valuation, scale
by a unit, and clear its row and column, then recurse. The
sum of the \(s_j\)'s is less than \(P\). The induced changes
on truncated polynomial spaces are still invertible. All
squarefree subsets on the diagonal survive, giving a diagonal
restriction of size \(2^N\) with entries
\(2^{\sum_{j\in S}s_j}\). If it factored through fewer indices
modulo \(2^P\), lift the factors and divide each product row
by its indicated power of two. The resulting matrix is integral
and the identity modulo two, so it has full rank over the
fraction field, impossible for the lifted product. Composing
the truncated substitutions on both sides of \(K\) gives the
result. A matrix with fewer nonzero rows or columns would
factor through those indices. \(\square\)

This applies to the packet substitution of [column bridge,
formula (6)](column-bridge.md) whenever the chosen integral
interface covers the crossing restriction. One may also apply
it to the direct sum of all packet kernels. In the basis after
selecting physical rows, the squarefree input words use at
most one copy of each such row. Equivalently, by doing the
argument packetwise and retaining all degrees up to the number
of selected rows in each packet separately, it survives the
per-packet degree cap of that algorithm. The theorem concerns
the **polynomial interface before assignment evaluation**.
It does not assert that substituting shared Boolean columns,
contracting the actual SAT row tensors or summing over nodes
preserves this dimension. Nor does dimension by itself imply
an evaluation time bound.

## 5. Shift-specific groupings still predict distant labels

Here is a consequence for layouts chosen with **full knowledge
of the shift**. Fix \(a=2u,\ R=\Theta(u^2),\ b=\Theta(u^{6/5})\)
and constant \(c,C\). Choose \(k=\lceil\log u\rceil\) and
\(v=\lfloor u/k\rfloor\). Use only the \(v\) valuations
\(i=0,k,2k,\ldots,(v-1)k\). For each choose any one shift of
that valuation. Keep the grouping used at that particular
shift. This yields a word of \(v\) symbols per owner, without
assuming a common grouping at any other shift.

**Theorem 7.** Suppose that for every chosen shift the aligned
matching fraction at resolution \(2^{i+k}\) is
\(O(u^{-1/2})\). This holds in particular if:

* locality (1) holds at that or any coarser resolution, or
* Corollary 5's global weight-test hypothesis holds, or
* the polynomial substitution interface of Theorem 6 has
  factorization dimension at most \(2^{K M/\sqrt u}\) for
  degrees through \(M\), with integral local maps on the
  two sides of each cut and no further assignment evaluation.

In the last case restrict to the cut and degrees furnished
by Theorem 4 and apply Theorem 6. In all cases the conclusion
of [seed radius, Theorem 6](seed-radius.md) holds for the new
words with \(v\) in place of \(u\). In particular, at some
sampling rate \(p\in[1/v,1]\) the starting word predicts
at least \(98\%\) of the terminal sampled entropy in the
averaged information sense, for any stationary alternating
walk of length \(2\le d\le(\log_{20}\log v)/2\). The sampling
obstruction of that note's Theorem 7 and Corollary 8 holds
as well, for row generators of these \(v\)-symbol words.

### Proof: converting one-sided cycles to equal marginals

At a chosen level the occupied children of a lower-prefix
node are indexed by \(z\bmod 2^k\); use \(\tau z=z+t/2^i\).
Keep the number \(m_z\) of real slots in each child. For the
pair of row child \(z\) and column child \(\tau z\), mark
both endpoints of each maximum matching edge as above. If
both sides have unmarked ports, all the unmarked group names
coincide across the pair. Set the edited common name to
this value. If either side has no unmarked ports set both
to zero. If the matching size is \(l\), the number of edited
ports is at most
\[
                    2l+|m_z-m_{\tau z}|.
\]
Indeed in the exceptional case the smaller size equals \(l\).
Complete the padded slots with the same names. Thus in every
node there is an array \(g_z\) of edited names such that the
row at child \(z\) uses \(g_z\) and its column uses
\(g_{\tau^{-1}z}\). In the uniform completed law the current
two **marginals** agree given all earlier address digits
and the packet. Pair exchangeability can fail because the
permutation is a long cycle. Equality of marginals given
earlier symbol pairs follows by averaging, and suffices for
all predictor comparisons.

Let \(E_0\) denote the sum over levels of the probabilities
of changing a real symbol, adding both sides. Write \(p_z=m_z/
\sum_z m_z\) within an occupied node. By the triangle inequality
\(\sum_z|p_z-p_{\tau z}|\le4\,{\rm TV}(p,{\rm uniform})\).
The sum of mean conditional divergences of the next address
digit from uniform is at most \(\log c\), by the chain rule
on packet and address under the real versus completed slot laws.
The binary divergence bound and Cauchy–Schwarz now give
\[
      E_0\le 2\sum_i\epsilon_i+
                    4\sqrt{v(\ln 2)\log c/2}=O(\sqrt v).      \tag{7}
\]
Here the sum is over just the selected levels. Disjoint
address digits are essential to this estimate.

### Proof: transmitting the edited symbols

For clarity, let \(h_j(q)\) denote the expected entropy of
the actual word at walk step \(j\), sampled at independent
rate \(q\) per coordinate. The conditional entropy of either
version of a word given the other on that sample is at most
\(q(b E_0+v)\), by sending a change mask and the changed
symbols. The completed edited predictor of
[seed radius, (8)](seed-radius.md) uses only equality of the
two next-symbol marginals given earlier pairs, as above.
The sum of the real edited conditional mismatch bounds is
at most \(\sqrt{2v(\ln2)\log c}\) as in that note's Lemma 5.
These facts give the two estimates below with
\(E=O((b+\log v)\sqrt v+v)\):
\[
 \begin{split}
 h_{j+1}(q)&\le 2h_j(q)+O(qE),\\
 {\rm loss}_{j\to j+1}(q,p)&\le (p/q)(h_j(q)+\log c)+O(qE)
                        \qquad (0<p\le q).
 \end{split}                                                   \tag{8}
\]
For the first inequality reveal the edited word at step
\(j\), predict the next edited word in increasing order,
then undo its edits. For the second use the smoothed completed
predictor on nested samples. Before applying it, overwrite each
input symbol by an independent uniform symbol with probability
\(1/v\); do the same on output. Unlike the unary case an
edit need not equal zero. The expected extra cost of guessing
the true changes on the input and output is at most
\((p+q)((b+\log v)E_0+3)\) by retaining just the actual
paths in the mixture. This proves (8) with an explicit kernel
given the arrays of edited names.

Choose \(p_0\) maximizing \(h_d(p)/p^{9/10}\) on \([1/v,1]\).
Balance implies this maximum is \(\Omega(bv^{9/10})=
u^{21/10-o(1)}\); hence \(p_0\le u^{-1/9+o(1)}\) from
\(h_d(p_0)\le\log M\). Iterate (8) backwards at rates
\(p_t=p_0 2^{A_t}\), \(A_0=0,\ A_t=100\cdot20^{t-1}\).
All rates are at most one eventually. Divide the total log
loss by \(h_d(p_0)\). The leading sum is at most
\(2\sum_{t=1}^d2^{A_{t-1}-A_t/10}<0.01\) because there are
only two sides and the first bound of (8) compares them.
The residual costs are
\[
 O\left(\frac{d2^{A_d} E}{bv^{9/10}}+\frac{d\log c}{b}\right)
   =o(1).
\]
Marginalizing out intermediate sampled words can only decrease
loss compared with the actual intermediate path. This proves
the information assertion and supplies a fixed nonempty
sample and predictor with loss at most \(0.02\) times its
terminal entropy, by averaging as in that note.

Finally the arrays use fewer than \(2^{vk+1}\) symbols per
packet. The log of the entire predictor menu is at most
\[
 \log(J+1)+Jb\,2^{vk+1}+v(d+1)+av,\qquad
                   J=\lfloor cM/2^{2u}\rfloor .
\]
This includes all choices of the translation residues. It
is \(o(nb/2^{2d})\) at \(M=6n\). The independent likelihood
ratio and walk-coloring proof of [seed radius, Theorem 7](seed-radius.md)
therefore applies without change, including its short-cycle
variant. \(\square\)

## 6. Which dimensions survive Boolean evaluation?

**Lemma 8.** Let \(C_0\) be any integral \(N\)-square matrix
over the two-adic valuation ring, \(v_2(\det C_0)<P\).
Evaluate every polynomial in the rows of
\({\cal S}_N(C_0)\) on the Boolean cube, i.e. form
\[
      E_{\beta,x}=\prod_j ((C_0x)_j)^{\beta_j},
          \qquad |\beta|\le N,\quad x\in\{0,1\}^N .
\]
The resulting matrix modulo \(2^P\) has minimum intermediate
dimension exactly \(2^N\), even if an arbitrary constant is
added to each of the \(N\) linear forms.

**Proof.** Translation by integral constants is an invertible
row change on degree at most \(N\). Use further invertible
linear combinations of the *forms* so that their coefficient
matrix becomes \({\rm diag}(2^{s_j})U\) with \(U\) invertible
over the ring, as in Theorem 6. Keep only squarefree products
of these transformed forms. After removal of the corresponding
row powers of two, the square evaluation matrix is invertible
modulo two. Indeed multilinearize with \(x_i^2=x_i\) and sort
by degree. Its degree-\(j\) diagonal block consists of the
permanents of all \(j\)-square minors of \(U\), equal to the
corresponding determinants in characteristic two. These
compound matrices are invertible by Cauchy–Binet. Boolean
evaluation on the multilinear basis is the subset inclusion
matrix, invertible over any ring. All row powers are below
\(P\), so the lifted-factor argument of Theorem 6 applies.
This proof allows extension coefficients: it does not assume
that a change of variables permutes the Boolean cube. \(\square\)

**Corollary 9.** Count only the matched edges of Section 3 whose
column owner's mate is in another packet, writing their total
as \(\epsilon' M\). There is an aligned minor of dimension at
least
\[
           (M/256)\min\{\epsilon',\sqrt{\epsilon'2^k/u}\}
\]
and valuation below \(P\) that applies with the **actual shared
column bits** rather than independent port indeterminates.
Consequently the packet substitution into the column functions
of these bits, with every target monomial through the selected
degree available, still has the exponential lower bound of
Lemma 8.

Indeed color packets independently as kept or discarded. Some
coloring retains at least one quarter of these matched edges
with column in a kept packet and mate in a discarded packet.
Use only kept packets and repeat the group cut and sampling
proof of Theorem 4 on this matching. The bits for selected
columns are distinct; their other occurrences cannot affect
any selected row. Fix all remaining bits. Lemma 8 now applies
directly. If the column functions factor through a hub, target
linear combinations compose on the left as in Theorem 6.

### Why the target degree convention matters

An actual physical row is used at most once. Lemma 8 allows
powers of one form, which can appear after transforming the
target basis. To restrict to the original squarefree target
products, define
\[
         B(C)_{S,x}=\prod_{j\in S}(Cx)_j .
\]
For arbitrary \(C\) the analogue of Lemma 8 is false. For
\(C=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\)
the product of the two forms on Boolean inputs is \(x_1-x_2\),
already the second form, even though the determinant is
\(-2\). A Cauchy-specific argument or a better selected minor
would be needed for the full \(2^N\) bound. For an exponential
bound with a constant loss neither is needed.

**Theorem 10 (squarefree target and Boolean source).** For every
\(C_0\) as in Lemma 8 the matrix of squarefree products
\(B(C_0)\) has minimum intermediate dimension at least
\(2^{N/32}\) modulo \(2^P\). The claim holds with arbitrary
integral constant offsets and after replacing the product rows
by all the affine Boolean channels
\[
          \prod_{j=1}^N l_{y_j}((C_0x)_j+c_j),\qquad
          y\in\{0,1\}^N,\quad l_1(z)=z,\ l_0(z)=1-z.
\]

**Proof.** Write \(D\) for the intermediate dimension of the
squarefree matrix. Let \(f_j\) denote the actual affine forms.
For every \(\beta\) of weight at most \(N\) put
\(\gamma_j=\max(0,\beta_j-16)\). The remaining
monomial is the product of 16 squarefree rows, taking the
indices of residual exponent at least \(j\) in layer \(j\).
An empty layer uses the constant row. Thus the full evaluation
matrix of Lemma 8 factors through at most
\(\#\{\gamma\}D^{16}\) indices: for each \(\gamma\)
use the 16-fold tensor product of the squarefree factorization,
restrict its columns to the diagonal input, multiply by
\(f^\gamma\) on these columns, and select the required rows.
All operations hold in the finite ring. In the generating
function for \(\gamma\) a
nonzero excess \(j\) costs \(16+j\). At \(x=4/5\),
the number of possibilities is at most
\[
    \left(\frac{1+x^{17}/(1-x)}{x}\right)^N<2^{N/2}
                 \quad(N>0).                                \tag{10}
\]
The last comparison follows by squaring the rational number.
The same factorization gives \(2^N\le 2^{N/2}D^{16}\).
Finally the basis change between products and affine channels
is the tensor power of an invertible integral two-by-two
matrix, since \(l_0+l_1=1\). \(\square\)

**Consequence.** In Corollary 9 the exponential bound with
exponent \(N/32\) holds even with the actual selected target
rows used just once and the actual two-ended Boolean source
bits. One can sum out unselected output bits of the channel
exactly because \(l_0+l_1=1\). This protects the bound before
applying the SAT constraints on those outputs. The remaining
operation of summing with the specific clause and variable
equality tensors is a further projection that can lower rank.

## 7. A sign table after complete contraction

Here we construct a test where **all** Boolean variables and all
physical row channels are summed. The remaining matrix indexes
two sets of literal signs at one fixed deformed node. The signs
are input parameters, not unsummed physical bits.

**Theorem 11.** Take \(L=2^{2u}\), \(t=1,\ T=1+2L\),
\(n=L/4\), \(u\ge2\), and \(k=\lceil\log u\rceil\).
There is a degree-two SAT family with \(M=4(n+1)\) real
incidences, in packets of length \(L\), whose fully contracted
sign matrix at \(T\) has minimum intermediate dimension at least
\(2^{n/32}\) modulo \(2^P\) for
\[
               P>2+n(a+1)+2n^2/2^k.                         \tag{11}
\]
This holds in particular at \(P\ge ML/u\). The bound tensorizes
for \(B\) disjoint copies with the right side of (11) multiplied
by \(B\) and exponent \(Bn/32\). A simultaneous grouping at
the target number of groups is not assumed in this test.

**Construction.** Use variables indexed \(0,\ldots,n\) with two
unit clauses per variable. Their two equality ports occupy the
same index in two separate packets \(V,V'\), both on slots
\(0,\ldots,n\). The clauses on the second occurrences go in
packet \(Q\) at the same indices. For the first occurrences
place clause \(j\ge1\) in packet \(P_{\rm in}\) at \(j-1\);
clause zero goes alone in a fifth packet \(R_0\). Every column
bit is shared by the variable packet and its clause packet at
the indicated physical positions. Label the column bits
\(X_0,X_1,\ldots,X_n\) and \(X'_0,\ldots,X'_n\).
The row index of the sign matrix varies the \(n\) signs of
\(P_{\rm in}\), and the column index varies the first \(n\)
signs of \(Q\). Sum each of the two remaining clause signs
over both choices. This is a linear projection of the full
sign table and removes their factors since \(l_0+l_1=1\).

**Proof.** The selected left sign channels depend just on
\(X=(X_1,\ldots,X_n)\). Their kernel matrix of linear forms
is the principal \(n\)-row, \(n\)-column prefix \(C\) of
the deformed packet. For \(H=2^k\), each aligned residue
pair has exactly \(n/H\) positions on each side. By the
aligned determinant calculation in Theorem 4,
\[
            v_2(\det C)\le n(a+1)+n^2/H .
\]
The linear forms are integral. In fact they equal their
ordinary shift modulo two. The last row misses, which
prevents an appeal to invertibility modulo two on this side.

Let \(J(X,y')\) be the contraction of the remaining factors
with \(X\) held fixed and the \(Q\) signs \(y'\) specified
in the basis \(l_{y'_j}\). It includes the equality factors
\[
    \prod_{j=0}^{n}
      [\, (1-f_j)(1-f'_j)+ f_j f'_j\,],
\]
where \(f_j,f'_j\) are the row forms in \(V,V'\) on the
two separate lists of bits. In each of \(V,V',Q\), the
coefficient of the bit at slot zero has valuation at least
two: the denominator has valuation \(v_2(1+j)\le a-1\)
since \(0\le j\le n\). Thus in the polynomial before summation
a monomial involving either dummy bit is divisible by four,
and one involving both by sixteen. Summing over the two
dummy bits and dividing by four gives an integral expression
whose residue is obtained just by setting both dummies to
zero. The single-dummy terms retain a factor two, the
two-dummy terms a factor four.

Modulo two the first \(n\) equality rows enforce
\(X_{j+1}=X'_{j+1}\) for \(0\le j<n\), and the last equality
row contributes one. The first \(n\) rows of \(Q\) read
\(X'_{j+1}\). Consequently \(J/4\) is the identity modulo
two after indexing the signs in the indicated order. This
is the promised invertible readout after summation of every
column. The sign matrix equals the affine channel matrix of
Theorem 10 times \(J\).

For the common factor four, a small precision point matters:
a general factorization of \(4B\) need not be divisible by
four in either single factor. Over the truncated valuation
ring reduce \(B\) by invertible operations to a diagonal,
pivoting on minimum valuation until the residual is zero.
The minimum intermediate dimension is the number of nonzero
diagonal entries, by the lifting argument in Theorem 6.
Thus that dimension for \(4B\bmod 2^P\) equals the dimension
for \(B\bmod 2^{P-2}\). Apply Theorem 10 and right
invertibility of \(J/4\). For copies use a block diagonal
linear matrix and the tensor product of the readouts,
paying two bits per copy. \(\square\)

This tests preservation under genuine SAT projection, with a
split by the two prescribed **sets of signs**, not a cut of
the grouped solver's internal network. The original formula
is easy at \(T=0\), and the table does not imply a time lower
bound on a fixed sign assignment. In particular an algorithm
is free to combine the two signs on one variable immediately.

## 8. A connected trivalent sign table across an actual group cut

We can require the large minor to come entirely from crossing
entries, and the clauses to be ternary with distinct variables.

**Theorem 12.** Take \(a=2u,\ u\ge2,\ L=2^a,\ n=L/16,\ H=2^k\)
with \(3\le k\le a-1\), \(t=1,\ T=1+2L\). Let
\(m=2n+1\). Use **any** connected cubic bipartite multigraph
on \(m/3\) clauses per side with its \(m\) edges as variables,
one occurrence at each endpoint. Each clause has three
distinct variables even if the graph has parallel edges.
There is a five-packet placement of the \(M=4m\) real
incidences and a partition into two groups satisfying (1)
at modulus \(2H\) such that the completely contracted
deformed count as a matrix of left signs versus right signs
has intermediate dimension at least \(2^{n/32}\) at
\[
                 P>2+n(a+1)+16n^2/H.                          \tag{12}
\]
In particular \(k=\lceil\log u\rceil\) suffices at the
source precision \(P\ge ML/u\) for large \(u\).

**Proof.** The divisibility of \(m\) by three follows from
\(n=4^{u-2}\). Index the variables \(0,\ldots,2n\). Use
the construction of Theorem 11 with \(2n\) replacing \(n\),
with the following changes. Put the left occurrences of
variables \(1,\ldots,2n\) in the input packet on the two sets
\[
 I=\{z+2Hj:0\le z<H,\ z\equiv0\bmod8,\ 0\le j<L/(2H)\},
        \qquad J=I+H+1 .
\]
Each has size \(n\). Place the left occurrence of variable
zero alone in its packet. The other three packets are as
before, with \(2n+1\) slots each. Put every left clause
in group A, and every other owner, including every column,
in group B. All input rows cross, yet none has a real column
at shift one modulo \(2H\), by the displayed residues. The
isolated left row also has no such column. Thus (1) holds
at this shift and resolution, even with all signs fixed.

On each side, replacing the table of output-channel assignments
by actual clause values for all sign choices applies per clause
the matrix \({\bf 1}{\bf 1}^{\mathsf T}-I_8\), up to a
permutation of signs. Each choice excludes precisely one
assignment. Its determinant is \(-7\), a unit, so this
change of table is invertible. Undo these transformations.
Sum the unused channel outputs on both sides, keeping the
left rows \(I\) and the first \(2n\) right rows. The right
readout on all \(2n\) input bits is four times an invertible
matrix by the dummy calculation above (\(2n+1<L/2\)).
Right multiplication by the inverse of its unit part and
restriction to inputs supported on \(J\) leaves four times
the affine channel on the \(I\)-by-\(J\) crossing matrix.

Each matched residue pair in this matrix has \(L/(2H)\)
positions on each side and valuation \(k\) in each
denominator. The calculation of (4) at modulus \(2H\)
gives a per-pair cost at most \(w s+2s(s-1)\) for
\(s=L/(2H)\), \(w=a+1-k\). Indeed the sum of valuations
of the differences among \(0,\ldots,s-1\) is
\(\sum_{j=1}^{s-1}v_2(j!)\le s(s-1)/2\).
The total cost is at most \(n(a+1)+16n^2/H\).
Apply Theorem 10 after the two-bit loss. \(\square\)

**Corollary 13 (balanced many-group example).** We can achieve
the scale \(R=\log M=\Theta(u^2)\), \(b=\Theta(u^{6/5})\),
\(r=2^b\), and all clause and variable degrees exactly three.
Use \(B\) copies of the packets, \(B\) a multiple of \(r\)
with \(\log B=\Theta(u^2)\), and in each copy use a third
variable packet and a third clause packet of the same shape as
the right pair. Thus \(M=6mB\), with \(7BL=O(M)\) slots.
Use \(r/2\) groups on each side of the cut. Within each copy
all non-left owners go to the same right group, distributing
copies equally. Distribute the left clauses equally among
the left groups. Ensure connectivity as follows. Order the
first-right and third clauses of each copy around an alternating
cycle and use one variable per cycle edge, using the remaining
variables as a perfect matching. This assigns all first-right
and third occurrences in that copy and connects them all.
Use one left clause for every pair of successive copies around
a cycle of copies, using two distinct variables of the first
and one of the next, without reusing an occurrence. Partition
the remaining left occurrences arbitrarily into triples.
The result is connected, with distinct variables per clause.
Each group has \(O(M/r)\) ports. At the indicated node the
test (1) holds exactly as before, and the number of pieces
is \(O(H M/L)\) if left clauses are assigned by copy except
for the linking clauses. Assign a linking clause to the group
of its first copy and the remaining clauses within each copy
to the same group. Each group then touches \(O(B/r)\) copies,
giving \(O(H M/(Lr))\) pieces per group.

Index the answer table by left clauses versus both sets of
right clauses. Undo the sign transformations and sum all
third outputs. The normalized readout now divides by eight
per copy: in the three dummy bits a term involving \(j\)
different dummies has valuation at least \(2j\) before the
sum, and at least \(j\) after normalization. Modulo two the
three copies of each active bit are forced equal by the
three-port equality, and the last row sees three zeroes.
Hence the unit readout remains invertible. Using a block
diagonal crossing restriction and Theorem 10, the sign table
has intermediate dimension at least \(2^{Bn/32}=2^{\Omega(M)}\)
at \(P>B(3+n(a+1)+16n^2/H)\), in particular at \(P\ge ML/u\)
for \(k=\lceil\log u\rceil\) and sufficiently large \(u\).
For \(u\) large the same placement therefore illustrates the
cost of a refinement of order \(u\) in the number of residues,
including actual SAT projections, at **one** evaluation node.
This family is a test of an input table. It gives neither a
simultaneous layout across all shifts nor a scalar time lower
bound. In particular the connecting clauses allow separate
computations after fixing a small number of connecting ports.

## 9. All balanced group cuts, with the sharp refinement scale

**Theorem 14.** At shift \(t=1\) and evaluation \(T=1+2L\),
let \(3\le k\le\lceil\log u\rceil,\ H=2^k,\ L=2^{2u}\).
Take the parameters and cubic clauses of Corollary 13, choosing
\(B\) a multiple of \((r/2)^2\) with \(\log B=\Theta(u^2)\).
One can construct a connected simple cubic clause–variable
incidence graph and a balanced \(r\)-group assignment on it
such that:

1. Locality (1) holds at resolution \(2H\). All piece and
   group bounds of Proposition 1 hold at that resolution.
2. Form the tensor indexed by the actual choices of signs in
   each group, with entries the **complete** deformed counts
   after every column and physical row is summed. Modulo
   \(2^P\), \(P\ge ML/u\), at every cut with between \(r/3\)
   and \(2r/3\) groups on one side, the minimum intermediate
   dimension is at least
   \[
                2^{\Omega(M\sqrt{H/u})}.                     \tag{13}
   \]
   This holds uniformly in \(k\) for sufficiently large \(u\).

In particular, for \(H=\Theta(u)\) the lower bound is
\(2^{\Omega(M)}\). No order of the groups can avoid such a cut.
The tensor here varies the signs jointly. The assertion does
not require computing all of its entries to evaluate one scalar.

**Wiring.** Index the \(B\) copies by a left and a right group
and a repetition number, with every pair equally frequent.
In a copy keep the entire left occurrence packet and isolated
left port in its specified left group on the row side only.
All column owners, variables, right clauses and third clauses
are in its specified right group. This keeps the load and
locality assertions. Clause position triples are arbitrary
within each group and each of the three types: reshuffling
these triples preserves variable identities at the column ends.

For explicit connectivity, within a right group take its
variables in any order. Place the first two thirds one to each
edge of an alternating cycle through all the group's right and
third clauses. Put the remaining third on a perfect matching
between them. Within one left group, order its copies cyclically
so every right group occurs. For each consecutive pair take
two left occurrences of distinct variables from the first
copy and one from the next, reserving different variables
for all uses. This takes three occurrences per copy. Partition
the rest of the left occurrences into triples within left
groups. Every clause has distinct variables, and the cycle
of copies joins the already connected right groups. This is
a simple cubic bipartite SAT incidence graph. The same packet
and sign calculation works for **any** other within-group
partitions into triples.

**Separating the sign tensor.** Apply the invertible clause
changes from Theorem 12, independently within each group.
The resulting tensor factors as an outer product over the
\(B\) physical copies: after undoing clause incidence all
remaining equality owners and packet interactions are within
copies. Linear maps on individual groups never raise the
intermediate dimension of any cut. Within each group one may
now project different output indices of the same copy
independently. Use the readout of Corollary 13 for *every*
copy. After canceling its invertible part there is a common
scalar \(8^B\), with the remaining input bits on the right
side of each copy freely indexable.

If fractions \(x,y\) of left and right groups lie on one side
of a cut, then \(2/3\le x+y\le4/3\). The two crossing
orientations have fractions \(x(1-y),(1-x)y\); their sum is
at least \(x+y-(x+y)^2/2\ge4/9\). Keep only the larger
orientation, at least \(2B/9\) copies. In all other copies
sum the left outputs and fix the right inputs to zero,
giving one per copy after the common scalar. This step avoids
any assumption about multiplicativity of rank in a finite ring.

**Selecting crossing rows.** Put \(s=L/(2H)\) and
\[
                l=\left\lfloor\frac{s}{4}\sqrt{H/u}\right\rfloor .
\]
In each retained copy keep just the first \(l\) values of
the index \(j\) in each residue pair of Theorem 12. Sum the
remaining left outputs and fix the remaining right bits to
zero. Since \(H\le2u\), \(1\le l\le s\) for large \(u\).
The determinant valuation per retained copy is at most
\[
  (H/8)\big(l(a+1)+2l^2\big)
       \le n(a+1)+ L^2/(256u).
\]
Even adding \(3B\) for the common scalar and counting all
copies, this is strictly below \(P\) for large \(u\) since
\(M=6(2n+1)B,\ n=L/16\). The selected matrix is block
diagonal on the retained copies, with total size at least
\[
  (2B/9)(H/8)l=\Omega(BL\sqrt{H/u}).
\]
Apply Theorem 10 to it and account for \(8^B\) by diagonal
reduction as in Theorem 11. This proves (13). \(\square\)

**Matching upper bound for this input table.** For fixed
geometry and \(P=\Theta(ML/u)\), the two-sided network from
Proposition 1 separates all sign arguments by group. Even
without its second solver, summing over all profiles and
codes gives at most \(2^{O(M\sqrt{H/u})}\) products of
functions of individual groups, since \(r^2\log M=M^{o(1)}\).
The hub entries are sign-independent. Every sign flattening
therefore has dimension at most this large. Together with
(13) this gives the exact exponent order for every balanced
group cut of this family. It matches the communication size
before the second solver, not that solver's time.

## 10. Bypassing the sign-table lower bound for a fixed input

**Theorem 15.** There is a choice of the wiring in Theorem 14
for which every single signed input can be evaluated in
\(2^{O(L+r\log B)}{\rm poly}(M,P)\) time and polynomial space,
including at every other deformation node. The same holds for
the original count. In these parameters \(L+r=M^{o(1)}\).

**Proof.** Linearly order the copies, using any one common order.
In each left group take the subsequence of its copies and
connect them cyclically by the left linking clauses described
in Theorem 14. Within each right group use the same subsequence
rule for that group's copies. In each copy create \(m/3\)
right clauses and \(m/3\) third clauses. Arrange these pairs
consecutively in the alternating cycle. Use two variables per
pair for its outgoing cycle edges and one for the matching
joining the two clauses in the same pair. Use variables of
that copy for all three. The only right-side edge leaving the
copy goes to the next copy's first clause. This changes no
owner group or packet. It creates exactly the required
connected cycle in every right group.

To compute a fixed scalar, hold a message at each cut of
the copy order. The only interactions between copies are the
clause triples just described. For each crossing triple carry
the prefix product of its unsatisfied indicators, a single
Boolean index, using physical row output bits **before**
they are summed. On completion multiply by one minus this
product. At most two triples per group cross a prefix because
the copies already processed in that group form a cyclic
interval. Closing a cycle costs no guess of an entire copy.
All shared column bits, variable rows and packet interactions
lie within one copy. For a fixed boundary assignment enumerate
its \(O(L)\) physical bits, evaluate the affine factors and
the local constraints, then accumulate contributions by the
outgoing indices. This is exact in the original coefficient
ring, without interpolation or inversion to obtain the node.

An explicit full message table would take exponential space.
For polynomial space instead compute an interval's scalar with
fixed input and output indices by splitting in half and summing
over the middle assignment. There are at most \(2^r\) middle
choices and \(O(\log B)\) levels. This gives the stated time
with polynomial space. The full table version instead gives
\(2^{O(L+r)}{\rm poly}(M,P)\) time. At zero use precision
above the variable count. \(\square\)

The sharp table example and the scalar algorithm use **the
same** instance family. The cost concerns different inputs to
the recurrence: the scalar algorithm interleaves signs of many
groups, avoiding a representation of the map from whole-group
sign words. To apply this particular algorithm to a general
input one would need a comparably cheap ordering of the copies
or a method for handling many unfinished clauses collectively.

## Reproduction

Run `python -B experiments/shift_window.py` in the research directory.
The [exact records](../results/shift_window.json) contain:

* 780 aligned and 780 offset Cauchy minors. Rational elimination,
  residue-pair estimates and modular pivot valuations are compared.
* 2,112 invertible integer two-by-two examples with entries from
  \(-3\) through 3 at precision one above determinant valuation.
  The full degree-two evaluation has four surviving pivots in
  all cases, the squarefree version has three in 296 cases.
* A three-variable, three-clause copy at \(L=16,H=8\), precision
  18, with the 512 sign entries summed directly over all 512
  column assignments, the normalized readout check and a separate
  projection after inverting the sign basis. The full sign cut
  has pivot valuations \(3,5,7,9\).
* Nine wired graphs at 4, 8 or 16 groups, covering 155,862
  balanced cuts. The tests check connectivity, port incidence
  and the retained-copy count, not ranks of these large tables.
  Separately, 38 exact large-parameter degree and valuation
  budgets are tested.
* Five fixed-sign inputs on four connected copies. Compare
  inclusion-exclusion over all 4,096 clause subsets to the
  unfinished-clause messages. Both procedures use the same
  recovered local output tensor. The five residues modulo
  \(2^{18}\) are \(0,237568,245760,253952,32768\).
