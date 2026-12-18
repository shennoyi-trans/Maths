# A hierarchy of exact tests for low-cut spin sums

This note continues [phase bins](phase-bins.md), using the same
three-colour representation at the integer counting point. A
comparison edge is a pair of arguments at one factor. Denote the
number of unequal comparisons of a colouring by \(K\). At precision
\(p\) we only need the terms with \(K<p\), by the ten-entry table.

## 1. The issue with a single scale

Take \(b\) spins and a comparison graph of degree at most six.
Partition it into connected pieces of size \(O(D)\), assigning
each vertex the colour of the root of its piece. One hidden change
can move \(O(D)\) vertices away from their references. The one-scale
argument charges all mismatched comparisons in the original graph
at this inflated cost, even when \(K\) itself is small.

Instead, build a sequence of reference graphs, one for each scale.
At each step we test the energy on a sparsifier of the **finer**
references. The test at the preceding coarser level bounds the
number of edges that must be read. There is a catch: a bound on
the total weight of the cut at a coarse scale need not bound its
cardinality divided by the scale. A bridge of weight one might be
essential. The following device accounts for all these light edges.

**Observation.** For a fixed graph with edges between pieces, any
disagreement between two reference colours either represents a
genuine unequal comparison or touches a nonconstant piece. The
number of internally connected nonconstant pieces is at most \(K\), independent of
their sizes. Thus it would suffice to keep the **unweighted degree**
of every reference vertex bounded. Spectral sparsification bounds
the number of edges in total, but a star would still have one
vertex of very large degree.

## 2. Repartition the sparsifier itself

Write \(G_0\) for the original comparison multigraph and set
\(k=p-1\). We will make a nested sequence of unweighted subgraphs
\(G_i\) on its vertex set. Edges are occurrences, counted separately.

**Solution: put the test on the actual colours of the endpoints.**
Take each sampled edge from the quotient with its original pair
of endpoint vertices. Read the actual endpoint colours to compute
an unweighted disagreement count. On target colourings this count is at most \(k\)
because the sampled edges are distinct original edges. Compare the
weighted cut of the reference graph to the weighted cut on these
actual endpoints by charging every nonconstant piece its total
weighted degree. The weighted degree is \(O(D)\), by the singleton
cut guarantee. The test still detects all cuts of cardinality much
larger than \(kD\). Crucially its own active edge count is at most
\(k\), and in the next round it uses **only** actual endpoint
colours, with maximum degree no higher than in the original graph.

The sampled graph could be a matching, so a fresh spanning tree in
that graph need not exist. The remedy is to reuse a single original
spanning tree at **every** scale, grouping by the number of still
sampled endpoints, not by the number of vertices. All tree
comparisons needed for this purpose must be locally available.

**Lemma 1 (one step).** Let \(G\) be any nonempty subgraph of
\(G_0\) with \(m\) edges and choose an integer \(D\ge64\).
There is a deterministic polynomial time construction of a subgraph
\(H\subseteq G\) with at most \(32m/D\) edges such that, for
every colouring with at most \(k\) changes along the original
spanning tree,
\[
             K_H\le k\quad\Longrightarrow\quad K_G\le 17D k.
 \tag{1}
\]
Here \(K_H,K_G\) count unequal physical endpoints, without weights.

**Proof.** In first-visit order on a depth-first tour of the fixed
tree, list the \(2m\) physical endpoints of \(G\), using consecutive
copies for repeated endpoints. Partition this list into intervals
of \(D\) entries and a final possibly shorter one. The change
count on this list is at most \(2k\), since the tree walk traverses
each edge twice and passing to a subsequence cannot increase the
number of changes. Thus at most \(2k\) intervals are nonconstant.
Project \(G\) to the intervals, discarding loops and retaining
multiplicity. The quotient has degree at most \(D\).

Use the exact rational construction in [phase bins, rational
implementation](phase-bins.md), on each connected component
separately, without rounding the final weights. It uses at most
\(16(\lceil2m/D\rceil-1)\) distinct edges. For each selected
interval pair choose one actual edge of \(G\) in that pair to
make \(H\). This is a subset even when two interval pairs project
back to the same pair of physical vertices. For the colouring of
intervals by their first entries, write \(R\) for the unweighted
quotient cut with multiplicities and \(W\) for the weighted
sparsifier cut on those references. Then \(R\le W\le5R\).
Each sparsifier vertex has weighted degree at most \(5D\) by a
singleton cut. Consequently
\[
 K_G\le R+2Dk,\qquad
 W\le 5D K_H+10Dk .
\]
Indeed any reference disagreement either also disagrees at the
chosen physical endpoints or touches one of at most \(2k\) changed
intervals. In combination these estimates give \(K_G\le17Dk\).
\(\square\)

**Lemma 2 (one-sided truncation).** Let \(G_{i+1}\) be the
output of Lemma 1 applied to \(G_i\). For \(J=\lceil\log_2
(2+b/(k+1))\rceil\), use \(D=64\) at every step, leaving
\(O(k+1)\) edges at the last level. Stop earlier at an empty
graph. For an edge \(e\) write \(\delta_e\) for its indicator
of unequal colours. Define \(Q=17D k\), and
\[
 B_i=\sum_{\substack{S\subseteq G_i\\|S|\le Q}}
       \beta_{|S|}\prod_{e\in S}\delta_e,\quad
 \beta_j=\sum_{a=0}^{\min(k,j)}(-1)^{j-a}\binom ja .
 \tag{2}
\]
Under the tree test \(K_T\le k\) the exact identity
\[
                   [K_0\le k]=[K_J\le k]\prod_{i=0}^{J-1} B_i
 \tag{3}
\]
holds in the integers, with \(K_i=K_{G_i}\).

**Proof.** If \(K_i\le Q\), binomial inversion gives
\(B_i=[K_i\le k]\). Suppose \(K_0>k\) but the test at level
\(J\) passes. At the **largest** index \(i\) with \(K_i>k\),
(1) forces \(K_i\le Q\). Thus \(B_i=0\), regardless of what
the lower-index truncations produce. If \(K_0\le k\), all tests
are one by nesting. This argument is pointwise for the actual
physical colours. \(\square\)

**Theorem 3.** For the undecorated paired family on an arbitrary connected
base and \(1\le p\le10b+1\), the exact scalar modulo \(2^p\) takes polynomial space with
time exponent at most
\[
 O\left(\log(2+b)+
 \frac{b^{7/8}+ p\log^2(2+b/p)}{\sqrt{\log(2+b)}}\right).
 \tag{4}
\]
In particular this reaches \(11/20\) through precision
\(p=O(b/((\log b)^{1/20}(\log\log b)^2))\) without expansion.

**Proof.** Enforce the tree test directly. Expand each original
right factor as \(U(x,x,x)+(U(x,y,z)-U(x,x,x))\) and retain
at most \(k\) marked differences globally. Multiply by (3).
If the filter passes there are at most \(k\) nonconstant triples,
so the factor expansion is exact. If it fails the product is
zero even for an incorrect truncated sum. Only the original
integer summands with \(K_0>k\) were lost, each divisible by
\(2^p\). Work over the integers after clearing \(2^b\) from the
left denominators and divide back exactly before reduction.

Cut the original spanning tree into connected bins of size
\(O(b^{3/4})\), using a bottom-up threshold \(b^{3/4}\) as in
phase bins. There are \(O(b^{1/4})\) bins, hence only that many
crossing tree links. Test them and the coarsest \(G_J\) directly
using \(O(b^{1/4}+k+1)\) wires, plus local counts. In each expansion
(2), orient every candidate edge toward one endpoint by a fixed
rule. The owning endpoint decides the mark and reads the other
colour on marked edges only. Use the ordered bin-pair subset codes
of [phase bins, Step 4](phase-bins.md), separately per level.
Internal choices are local. For each \(i\) the total length is
\[
 O\big(\sqrt b+(k+1)\log(2+|G_i|/(k+1))\big).
\]
The analogous original-factor code has the same bound with \(b\)
in place of \(|G_i|\). For each level guess the total number of
marks in each bin to enforce its degree cutoff and multiply
\(\beta_j\) once outside the contraction. No capacity is shared
between different tests. Every marked set at every level has its
own unique encoding, even for repeated physical edges. Summing the
lengths gives the numerator in (4) up to a constant.

The total cost of guessing request counts, bin subtotals and
signed digits is \(O(\sqrt b\log^2(2+b))\) in the exponent.
Each bin sees \(O(b^{3/4}\log(2+b))\) bits and uses the same
local time exponent since every physical vertex has bounded
degree at each level. This is below \((b^{7/8})^{9/10}\) for
sufficiently large \(b\). All values have polynomial bit length
by counting choices before cancellation. Apply the Boolean
contraction bound as in [phase bins](phase-bins.md) and add
the alternating term. The precision claim follows by substitution
or monotonicity up to constants. \(\square\)

## 3. A shared budget from local intervals

The tree disagreement count is shared by every level. A change
of colour between two consecutive endpoint entries can be charged
to a step of the physical tree walk. A single step may be charged
at all levels. In the extreme, one change can be hidden inside
one interval on every scale. One tempting approach is to avoid
charging a test at every scale.

For each level write \(E_i=G_i\setminus G_{i+1}\), so that the
\(E_i\) and the coarsest graph partition the edge occurrences.
Guess the actual numbers of disagreements \(a_i\) in these
disjoint sets, with total at most \(k\). To rule out erroneous
guesses test equality \(K_{E_i}=a_i\) by binomial inversion on
the domain of possible errors conditional on correct coarser
guesses. This still needs a summable upper bound on the
conditional errors. The raw tree changes alone do not supply it.

**Counterexample to direct degree sharing.** Fix \(k=1\).
For the univariate filter padded to degree \(Q\), its expansion
on a set with \(Q+1\) mismatches leaves a nonzero error. On
several levels, truncating the **product** by total degree \(Q\)
can also leave a nonzero error even when the individual filters are
exact. For example two levels with two mismatches each give
\((1-t^2)^2\), whose degree-two truncation is \(-1\) at one.

## 4. Why a single block of linear checks is expensive

The tests above verify an upper bound on the number of disagreements
using graphs only. A direct route to a shared budget is to place
constraints on the **tree gradients**. On the tree the exact
colouring is determined by a root value and a sparse list of
nonzero edge differences. For a second spanning tree the same holds.
The map between these two lists is a network matrix. Its rows
need not be sparse, but it admits a linear-size arithmetic circuit
via prefix sums on the first tree and differences on the second.

For a purported list of differences \(d\) on the whole graph,
the task is to verify membership in the image of its incidence
transpose. A short random projection can separate the inconsistent
lists simultaneously. Because the data are sparse, one would like
to compute every projected coordinate by a sum over just the
nonzero entries. A dense projection at each bin would use too
many wires. A linear combination of cycle
checks is a circulation. If the part of a sparse list on which a
circulation must be evaluated is known, the cost of querying a
dense circulation is local. Only one residue per bin is needed
for each check. For a supply of \(t\) circulations this costs
\(O(t)\) wires per bin. The issue is the total over the bins.

### Separate checks on each layer

At level \(i\), let a comparison of \(G_i\) be *owned* by the
largest level containing it. Suppose all higher levels have
already been verified. The newly owned mismatches belong to
disjoint sets. We can afford to encode their positions at
\(O(k\log(2+b/k))\) total cost. What is missing is a short
verification that no unreported mismatch occurs. The conditional
range lemma certifies at most \(O(k)\) missing positions per level,
even if the guessed count at that level is zero.

Consider replacing binomial inversion by linear tests. Let the
two bins on a bundle of \(m\) edges have endpoint words \(x,y\).
If their Hamming distance is at most \(q\), a code of distance
\(q+1\) gives a deterministic test of equality via syndromes.
This still costs order \(q\log(m/q)\). But the candidate words
themselves are pieces of a longer word with a sparse tree
gradient. The same gradients participate in many different tests.

**Lemma 4.** For an unrestricted binary word pair, a matrix of
equality tests, each a sum of products of a function of the first
word with a function of the second, needs at least
\(\sum_{i\le\lfloor q/2\rfloor}\binom mi\) products to separate
equality (value one) from distances \(1,\dots,q\) (value zero) over a field. Allow arbitrary answers
at larger distances. Indeed on the ball of radius \(\lfloor q/2\rfloor\)
the matrix is the identity. This is a restriction on checking
unconstrained endpoints separately. It suggests combining checks
*across* levels and retaining information from the tree.

## 5. Signed links and the dense end at full integer precision

**Lemma 5.** Give every comparison a preferred relation
\(X_u\oplus X_v=\sigma_e\) on bits. Count violations instead
of unequal colours. Lemmas 1 and 2 work with \(D=256\) and
the same \(17Dk\) cap, stopping when at most \(64(k+1)\)
physical edges remain. Above that stopping size each step
at least halves the number of physical edges.

**Proof.** Fix a spanning tree and choose offsets \(s_v\) by
propagating all its preferred relations from a zero root. In
the bits \(y_v=X_v\oplus s_v\) tree violations are changes.
Use these bits on the interval list. The new sign of an edge
is \(\tau_e=\sigma_e\oplus s_u\oplus s_v\). For endpoints in
intervals \(A,B\) put both edges
\[
             (A,j)(B,j\oplus\tau_e),\qquad j=0,1
\]
in the quotient, dropping only ordinary self-loops. In particular
an internal flip gives two parallel edges. Each lifted vertex
has degree at most \(D\). For reference \(r_A\) give \((A,j)\)
the bit \(r_A\oplus j\). The cut has size \(2R\) for \(R\)
signed reference violations. Sparsify the lift componentwise and
project selected representatives to a **set** of physical edge IDs.
The number retained is at most
\(16(2\lceil2m/D\rceil-1)\le64m/D+16\le m/2\) for \(m>64\).

The weighted lifted cut is at least \(2R\). The two lifts of
a nonconstant interval have combined weighted degree at most
\(10D\). Away from these intervals a crossing representative
must come from a physical violation, and at most two selected
lifted pairs can charge the same physical ID. Hence
\[
        2R\le 10D K_H +20D k,\qquad K_G\le R+2Dk.
\]
This proves (1) and gives (3) with signed indicators. No assumption
of sign consistency around cycles was used. \(\square\)

**Theorem 6.** Take a simple cubic formula with variable \(i\)
negative at clause \(i\) and positive at the distinct clauses
\(P(i),Q(i)\), where \(P,Q\) are permutations and neither fixes
any point. Equivalently the unique minority occurrences form a
matching after independent choices of variable polarity. For
\(0\le H\le n\) one can compute every integer coefficient of
the [return expansion, Proposition 6](exterior-completion.md)
with \(0\le n-2|F|\le H\) in polynomial space and time of exponent
\[
 O\left(\log(2+n)+
 \frac{n^{7/8}+(H+1)\log^2(2+n/(H+1))}{\sqrt{\log(2+n)}}\right).
 \tag{5}
\]
There is no expansion hypothesis. These coefficients count
solutions by the number of starts of true runs on \(P\)-cycles,
with no start on a constant cycle.

**Proof.** Write \(X_i=[i\in QF]\) and \(Y_i=X_{Q(i)}\).
Work one size \(s=|X|\) at a time and set \(h=n-2s\).
The exact weight is the product over oriented \(P\)-cycles
of the traces of ordered products of
\[
 M_i(X_i,Y_i)=
 \begin{pmatrix}1&0\\-1&0\end{pmatrix}^{X_i}
 \begin{cases}
 \begin{pmatrix}1&1\\0&1\end{pmatrix}&Y_i=0,\\
 \begin{pmatrix}-1&-1\\0&0\end{pmatrix}&Y_i=1 .
 \end{cases}
\]
The first matrix is on the left even at simultaneous insertions.
The two lists of preferred flips are
\((i,P(i))\) and \((Q(i),P(i))\). A nonzero trace product
forbids 11 on either list, by the two consecutive insertion zeros
in (8) of the return expansion. Each list has \(2s\) ones counted
with incidence, so each has exactly \(h\) violations, all 00.
In particular \(h\ge0\). Conversely at fixed size, passing the
cutoff \(k=2h\) forces the two lists to have exactly \(h\)
violations each, since on either list the number of 00 edges
minus the number of 11 edges is \(h\).

First assume the comparison graph connected. Choose a spanning
tree containing all but one edge of every \(P\)-cycle, extending
the resulting paths by edges of the second list. Use the connected
tree bins of Theorem 3. A closing edge crossing bins must have
at least one crossing along its tree path. The paths are disjoint,
so the total number of crossing \(P\)-edges is at most twice
the number of crossing tree edges. Thus one can retain every
matrix index on a cycle and the actual \(X_{P(i)}\) at site
\(i\) using \(O(n^{1/4})\) shared bits. Sum internal trace
indices locally, including those of short cycles.

Use the baseline \(M_i(X_i,1-X_{P(i)})\), with the difference
from this baseline marked to read the real \(X_{Q(i)}\).
Retain at most \(h\) marks. This expansion of an ordered product
is exact on every passing word since only a failed flip of the
second list can give a nonzero difference. Multiply by (3) of
Lemma 5 and enforce the tree test and the size by bin subtotals.
On a failing word the filter removes the entire truncation.
Every comparison in the second list still tests the original
endpoints, independent of the matrix expansion. Use Theorem 3's
subset codes, signed digits and degree bounds with \(2h+1\)
in place of \(p\). Local and global integers have polynomial
bit length by the triangle inequality before cancellation.
The number of levels is \(O(\log(2+n/(h+1)))\).

For disconnected graphs both permutations preserve each component.
Convolve the component polynomials indexed by the nonnegative
slack \(h\), discarding degrees above \(H\). All loops over
degrees and components are polynomial. For \(1\le t\le H+1\),
\(t\log^2(2+n/t)=O((H+1)\log^2(2+n/(H+1)))\) by writing
\(t=(H+1)/a\) and bounding \((\log a)^2/a\).
For components of size below \(\sqrt n\) even direct enumeration
is within (5), and the rest have logarithm comparable to \(\log n\).
This proves (5). \(\square\)

For either exponent \(1/2+\epsilon\), \(\epsilon=1/20\) or
\(1/10\), (4) and (5) respectively allow
\(p=O(b/((\log b)^\epsilon(\log\log b)^2))\) or
\(H=O(n/((\log n)^\epsilon(\log\log n)^2))\).
In the transitive case [Theorem 9](exterior-completion.md)
puts exponentially little relative weight in the two sublinear
ends together. The middle is needed even to get most of the mass.

## 6. How much of the middle can a comparison test cover?

Let \(Z\) be the full count of Theorem 6. Take a uniformly random
solution \(T\) and write \(X=X(T)\) for its start vector.
Use \(w(x)=\#\{T:X(T)=x\}\), so no cancellation is left inside
this distribution. Write \(c\) for the number of \(P\)-cycles.

**Proposition 7 (removing starts).** For every pair of permutations
in Theorem 6, including disconnected instances,
\[
             \max_x w(x)/Z\le 2^{-n/65536}.
 \tag{6}
\]
Consequently a subexponential list of signed comparison graphs
on \(X\), each with \(o(n)\) components and with at most \(o(n)\)
violations allowed, captures at most \(2^{-n/65536+o(n)}\) of
the answer. The edge sets and signs can vary with the list entry.

**Proof.** It suffices to consider feasible \(x\). Let \(s=|x|\).
If \(s<n/256\), the gap product and the independent set estimate
of [Theorem 9](exterior-completion.md) give
\[
    w(x)\le2^c(n/s)^s\le2^{c+n/32},\qquad
    Z\ge2^c(5/4)^{n/5}>2^{c+n/16}.
\]
Use one for the power at zero. The last inequality follows from
\((5/4)^{16}>2^5\).

Otherwise, for each start \(i\) let \(d_i\) be the distance
from the preceding start, using the entire cycle for a sole
start. For any subset \(A\) of the starts, fill the final run
of zeros immediately before each member of \(A\) with ones.
Every new one has its predecessor true and no true variable
loses support. The new start set is exactly \(x\setminus A\).
For fixed \(x,A\) the old word is recovered by giving just the
length of each filled run, between 1 and \(d_i-1\). These ranges
are defined using the original starts even for consecutive
deletions. Thus
\[
 Z/w(x)\ \ge\ \prod_{i\in x}(1+1/(d_i-1))
       \ \ge\ \exp\left(\sum_{i\in x}1/d_i\right)
       \ \ge\ \exp(s^2/n).
 \tag{7}
\]
Here \(\sum d_i\le n\). Finally one bit per component and the violated edges of
a fixed spanning forest determine the full word. The number
of encodings is \(2^{o(n)}\) by the binomial bound. \(\square\)

**Theorem 8 (many independent parity constraints).** Let \(A\)
be any binary matrix with \(n\) columns and rank \(r\). Let
\(r_C\) be the rank of the columns at sites \(i\) where each
of \(i,Q^{-1}i,Q(P^{-1}i)\) belongs to a \(P\)-cycle of length
at most \(C\). For every binary vector \(a\) of matching size,
\[
 \Pr(AX=a)\le(1-2^{-3C})^{r_C/(27C^2)} .
 \tag{8}
\]
In particular for bounded cycle lengths even a linear number
of independent dense checks, with a subexponential list of
acceptable syndromes, captures an exponentially small fraction.
This statement applies to the weighted start distribution at
full precision. The comparison graph need not be connected.

**Proof.** Choose \(r_C\) independent eligible columns. At \(i\)
use the region of at most three whole cycles just specified.
Its size is at most \(3C\). Each site belongs to at most \(3C\)
regions because the three site maps are permutations. Greedily
keep regions with no overlap and no clause meeting two regions.
The number removed per step is at most \(3C\cdot3\cdot3C\)
including the region itself, since a whole cycle has only
the \(Q,Q^{-1}\) neighbours outside itself.

Fix any exterior with a completion. Different regions now have
independent uniform local completions. In a kept region two
such completions are all ones and all ones except a zero at
\(t=P^{-1}i\). Setting complete cycles to one gives every new
true variable a true predecessor. The zero can only cost
support at \(i,Q(t)\), which have alternative predecessors
\(Q^{-1}i,P^{-1}Q(t)\) set to one inside the region and distinct
from \(t\) by simplicity. At \(t\) the negative literal succeeds.
The two completions change exactly the single start bit at \(i\).

Partition each local list into this pair and singletons.
Condition on which part is used in every region. If \(j\)
pairs are active, at most one of their \(2^j\) equally likely
choices gives syndrome \(a\) by column independence. Average
\(2^{-j}\) using independence and pair probabilities at least
\(2^{1-3C}\), then average over the exterior. \(\square\)

### Arbitrary cycle lengths

**Lemma 9 (long zero runs).** For any \(0<\delta\le1\) there
are constants \(B\) and \(c>0\) depending only on \(\delta\)
such that, except on a fraction \(2^{-cn}\) of solutions, fewer
than \(\delta n\) sites belong to zero runs of length at least
\(B\) on \(P\)-cycles. Count an all-zero cycle as one run.

**Proof.** Take \(J=\lceil 4/\delta\rceil\), \(L_0=2\), and
choose successive integers \(M=L_{j+1}>L=L_j\) with \(M\ge8\)
and
\[
  3 H_2(1/M) \le (\delta/12)\log_2(1+1/L),
\]
where \(H_2\) is binary entropy. Put \(B=L_J\). If at least
\(\delta n\) sites are in runs of length at least \(B\), some
band \([L,M)\) contains at most \(\delta n/4\) sites. Work at
one such fixed band. Let \(U\) be the union of runs of length
at least \(M\). There are at most \(2^{3nH_2(1/M)}\) choices
for \(U\). Record the first and last sites of the noncyclic
runs and one designated representative of each whole cycle.
Each of the three sets has size at most \(n/M\).

Fix \(U\). For a solution in this class fill \(U\) with ones.
This preserves satisfaction by the predecessor rule. Take
candidates \(t\in U\) with \(Pt\in U\), excluding those for
which \(u_t=Q^{-1}Pt\) lies in the intermediate band of the
original solution. There are at least \(\delta n/2\) candidates,
since at most \(|U|/M\) sites lack the successor and the map
\(t\mapsto u_t\) is bijective. Keep a set of at least
\(\delta n/6\) candidates with no two related by this map,
by greedy selection in a graph of maximum degree two.
Use a deterministic tie rule, allowing the set to depend on
the input solution.

For any subset \(S\) of these candidates ensure that every
\(u_t,\ t\in S\), is true. If still false, fill backwards
along \(P\) from that site through zeros up to the first one,
or fill its entire all-zero cycle. Use the state just after
filling \(U\) for all such decisions and take the union.
The individual lengths are in \(\{0,\ldots,L-1\}\), since
the target lies in \(U\), is already true, or is in a short
run. Finally reset \(S\) to zero. All newly true sites have
their \(P\)-predecessor true unless they are \(Pt\) for a
reset site \(t\), in which case \(u_t\) is true. Originally
true sites never lose an originally true predecessor.

From the output and \(U\) recover \(S\) as its zeros on \(U\).
The individual lengths now suffice to restore the original
solution, by zeroing \(U\) and the recorded backward intervals.
Thus weight each produced output by \(L^{-|S|}\). For fixed
\(U\) the total weight received by any solution is at most one,
even for overlapping fills or input-dependent candidate lists.
Each input produces weight at least
\((1+1/L)^{\delta n/6}\). Summing over \(U\) and bands proves
the claim with exceptional fraction at most
\(J(1+1/L_{J-1})^{-\delta n/12}\), exponentially small for
sufficiently large \(n\). \(\square\)

**Theorem 10.** For every fixed \(\alpha>0\), uniformly over
all the formulas of Theorem 6, all binary matrices \(A\) of
rank \(r\ge\alpha n\), and all syndromes \(a\),
\[
                     \Pr(AX=a)\le 2^{-\Omega_\alpha(n)} .
 \tag{9}
\]
The same bound holds for a list of \(2^{o(n)}\) matrix and
syndrome pairs and for at most \(o(n)\) errors among \(O(n)\)
checks per pair.

**Proof.** Assume \(0<\alpha\le1\). Use Lemma 9 with
\(\delta=\alpha/10\). Choose \(r\) independent columns \(i\).
Put \(t=P^{-1}i\). Form a region from the backward \(P\)-paths
of \(B\) sites ending at each of
\[
           t,\quad P^{-1}t,\quad i,\quad Q^{-1}i,\quad P^{-1}Qt .
\]
Stop on covering a whole cycle. Each region contains at most
\(5B\) sites and each site belongs to at most \(5B\) regions,
by bijectivity. Colour the regions greedily in at most
\(K=175B^2\) classes so no two regions in a class overlap or
share a clause. Each site has at most six other sites sharing
a clause. Call a region good for a solution when every one
of its five paths contains a true site or covers a whole cycle.
Outside the exception in Lemma 9, at most \(5\delta n\) chosen
columns have a bad region. Thus some class has at least
\(\alpha n/(2K)\) good regions.

Fix one class and fix the exterior. In any region admitting a
good completion, there are two completions differing only at
\(t\) and changing only start \(i\). Indeed take a good
completion and fill the suffix of each path from its first
true site in forward order, filling any whole cycle completely.
This preserves satisfaction and makes all five targets true.
Resetting \(t\) is safe by the alternative predecessors in
Theorem 8. The incoming predecessor \(P^{-1}t\) stays true,
so \(t\) itself never becomes a start. Moreover \(Pt=i\)
is inside the region, so no other region or exterior start
changes. Choose one such pair per capable region.

For exteriors admitting fewer than \(\alpha n/(2K)\) capable
regions the event of that many good regions is empty. On all
other exteriors apply the independent pair argument of Theorem
8 with region size at most \(5B\). Bounding the joint event by
the syndrome probability avoids conditioning on goodness inside
the regions. The resulting bound on (9) is
\[
 J(1+1/L_{J-1})^{-\delta n/12}
       + K(1-2^{-5B})^{\alpha n/(2K)}.
\]
The list extension follows by the union and binomial bounds.
\(\square\)

## 7. Exact cancellation of dense Fourier characters

**Theorem 11.** For every fixed \(\alpha>0\) there is
\(\eta_\alpha>0\) such that for every subset \(D\) of at least
\(\alpha n\) starts,
\[
  \left|\sum_{T\ {\rm satisfying}}(-1)^{|D\cap X(T)|}\right|
                   \le 2^{-\eta_\alpha n} Z
 \tag{10}
\]
for all sufficiently large \(n\), with no cycle or expansion
restriction. More precisely a fixed set of variables can be
summed out first, leaving only exterior assignments that have
no successful test (11) at that set. The absolute mass of these
exteriors, counting every completion, satisfies the same bound.

**Proof.** Choose \(D'\subseteq D\) of size at least
\(|D|/7\) such that no clause contains two variables of
\(S=P^{-1}D'\). This is greedy in maximum degree six. Fix all
variables outside \(S\). The remaining truth choices are
independent. For \(t\in S\) put \(i=Pt\). Test the four conditions
\[
        T_{P^{-1}t}=T_i=T_{Q^{-1}i}=T_{P^{-1}Qt}=1.
 \tag{11}
\]
All these variables share a clause with \(t\) and are distinct
from it. They are exterior, even when some coincide with one
another. If (11) holds, both values of \(T_t\) are feasible for
every otherwise feasible choice. The only changed start is
\(i\in D\), so the summands cancel exactly in pairs.

It remains to bound the probability that no test passes. Use
the paths and classes of Theorem 10 for \(D'\) with
\(\delta=\alpha/70\). Outside the long-run exception some
class has at least \(\alpha n/(14K)\) good regions. Condition
now on the exterior of **that fixed class** for each class in a
union bound. A region admitting a good completion has a completion
passing (11), by the suffix fills. The test lies entirely in
the region. Conditional independence thus bounds the probability
of no passing test together with this many good regions by
\((1-2^{-5B})^{\alpha n/(14K)}\) for that class. Sum over the
classes and add the exceptional probability. The initial choice
of \(S\) was independent of the solution. This avoids making
a pairing choice that could change after flipping a bit.
\(\square\)

There is a joint version. For a binary matrix whose row space
has minimum distance \(\alpha n\) and dimension \(d\), Fourier
inversion gives relative error at most
\((2^d-1)2^{-\eta_\alpha n}\) from uniform for every attainable
ambient syndrome in the image, with uniform reference \(2^{-d}\).
For \(d\le\eta_\alpha n/2\) this error decays exponentially.
An individual absolute error below one half after scaling by
\(Z\) would be needed for integer rounding. The bound above
controls relative error. The remaining exact computation must
account for the surviving exteriors and any amplification from
summing over characters.

## 8. Passing from signed sums to actual counting bits

**Corollary 12.** Fix \(\alpha>0\). Let \(S\) be any set of at
least \(\alpha n\) variables with no two in a common clause.
For each feasible exterior \(e\) of \(S\) let \(f(e)\) be the
number of variables in \(S\) with both truth values allowed.
For constants \(\rho,\eta>0\) depending only on \(\alpha\),
\[
     Z=\sum_e 2^{f(e)},\qquad
     Z_{\rm low}=\sum_{e:f(e)<\rho n}2^{f(e)}
     \le 2^{-\eta n}Z,\qquad
     Z\equiv Z_{\rm low}\pmod {2^{\lceil\rho n\rceil}}.
 \tag{12}
\]
This holds for the full unsigned count, simultaneously for
all sufficiently large input sizes. A greedy choice always
permits \(\alpha=1/7\).

**Proof.** The equality and congruence follow by summing the
independent choices on \(S\). Use the proof of Theorem 11
with \(D'=PS\), \(\delta=\alpha/10\), and the same path
colouring. Outside the exception there is a class with at
least \(m=\alpha n/(2K)\) capable regions. For a fixed class,
condition on its exterior. If at least \(m\) regions are capable,
their tests succeed independently with probabilities at least
\(q=2^{-5B}\). For the number \(Y\) of successes,
\(\mathbb E[2^{-Y}]\le (1-q/2)^m\), conditionally.
Each success contributes a free variable of \(S\), so the
probability that \(f<qm/4\) on these exteriors is bounded by
\(2^{qm/4}(1-q/2)^m\le e^{-qm/4}\).
Take \(\rho=q\alpha/(8K)\), sum over the \(K\) classes, and
add the long-run bound. Probabilities here weight exteriors
by their numbers of completions. This proves (12). \(\square\)

The residual predicate is explicit. For each \(t\in S\) define
\[
   a_t=T_{P^{-1}t}\lor T_{Q^{-1}t},\qquad
   b_t=(\neg T_{Pt}\lor T_{Q^{-1}Pt})
              \land(\neg T_{Qt}\lor T_{P^{-1}Qt}).
\]
The two bits test whether one and zero are allowed, respectively.
Eliminate \(T_t\) with factor \(a_t+b_t\) over the integers,
also retaining every exterior-only clause. Through precision \(p\),
keep at most \(p-1\) occurrences of the second term in
\[
                   a_t+b_t=(a_t\oplus b_t)+2a_tb_t .
\]
At precision one this leaves the entire network of local parity
conditions \(a_t\oplus b_t=1\). The number of surviving solutions
alone does not bound the cost of finding them. In particular
the all-zero exterior contributes one at every precision.
The task left by (12) is an exact contraction with many overlapping
predicates even in the term with no marked factors.

**Proposition 13 (size of the exact residue).** Suppose \(P\)
is a fixed-point-free involution and \(Q\) maps its pairs to
pairs with no pair fixed. For every independent set \(S\) as
above, there are at least \(2^{n/6}\) feasible exterior words
with \(f=0\). This holds even if \(S\) is chosen after reading
the entire formula. Taking \(Q\) cyclic on pairs gives connected
examples of every even size at least four.

**Proof.** Set each \(P\)-cycle to a constant bit. All such words
are satisfying. Require every cycle touching \(Q^{-1}S\) to be
zero, leaving at least \(n/2-|S|\) free cycles. For a selected
\(t\), its predecessor on the \(P\)-cycle is exterior. If the
cycle bit is zero, both predecessors of \(t\) are false, forcing
zero. If it is one, the clause at \(Pt\) needs \(t\) or
\(Q^{-1}Pt\). The latter is paired with \(Q^{-1}t\), hence
zero, forcing one. Every pair has at least one exterior site.
All these exteriors are distinct, and \(3|S|\le n\) by disjoint
clause incidences. \(\square\)

In fact for arbitrary \(Q\) the bound \(2^{c-2|S|}\) follows
by zeroing the cycles touching either \(Q^{-1}S\) or
\(Q^{-1}PS\), provided \(P\) has no fixed point. These are
counts of surviving terms. For the paired example they can
be summed by a constant-size transfer matrix along the cycle
of pairs. Their number obstructs listing them individually.

## 9. Reproduction

Run `python -B experiments/multiscale_filter.py` and then
`python -B experiments/start_cancellation.py` from the research
directory. The [first record](../results/multiscale_filter.json)
includes 29,268 colourings, 42 precision tests, 610 formulas
and 56,016 start words. Small cases keep the full quotient and
use exhaustive conditional caps to exercise overflow. Two larger
instances run the rational sparsifier, including all 64 lifted
cuts of the signed example. The [second record](../results/start_cancellation.json)
adds a disconnected example. It checks deletion multiplicities,
decoding at small run thresholds, the local switches, and the
surviving signed sum against a full Walsh transform on 19,891 masks.
The small run thresholds test the maps independently of the
asymptotic entropy inequality. These experiments implement the
finite identities only. The running times use the source contraction
result as in [joint contraction](joint-contraction.md). This
note is separate from the formalized representation-width result.
