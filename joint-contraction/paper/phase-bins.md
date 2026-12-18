# Passing low digits through weakly connected regions

The three-colour scalar of [paired boundary, Section 4](paired-boundary.md)
has two ground colours. A cut separating them may be tiny compared
with the region it encloses. This note removes the expansion
hypothesis by separating changed regions from constant ones.
It also gives a version for prescribed local permutations of the
colours.

**Theorem 1.** Let \(b\) denote the number of left vertices of a
connected cubic bipartite multigraph and \(1\le p\le 10b+1\).
For the undecorated paired SAT family the exact answer modulo
\(2^p\), including the twist correction, is computable in polynomial
space with exponent
\[
 O\left(\log(2+b)+
 \frac{b^{7/8}+p D}{\sqrt{\log(2+b)}}+
 b/D\right),\quad 1\le D\le b.
 \tag{1}
\]
This uses the source contraction method as in
[loop interaction, Proposition 6](loop-interaction.md).
In particular, on **every** base the target exponent holds for
\(p=O(b/(\log b)^{3/5})\) by using \(D=\lceil(\log b)^{11/20}\rceil\).
There is no lower
bound on the cut size, girth, or expansion. At larger \(p\) the
same algorithm can fall back to the original source time bound.

**Proof.** Treat the right weights as functions on the three
incident colours. Give every right vertex a uniquely determined
auxiliary colour, that of its first incident left vertex in an
arbitrary fixed order. For a colouring of nonzero weight modulo
\(2^p\), fewer than \(p\) right vertices are dirty. Hence there
are at most \(2(p-1)\) edges with different endpoint colours.
The position of a dirty vertex itself need not be transmitted.

Partition a spanning tree into connected pieces of size at most
\(3D\) by repeatedly detaching a lowest rooted subtree of size at
least \(D\) and keeping the final remainder. Guess whether each
piece contains a tree disagreement. At most \(2(p-1)\) pieces
contain a change. Outside those pieces every vertex colour is
constant within its piece. At most \(6pD\) vertices remain in
damaged pieces. Guess the colours of all undamaged pieces as well.
This takes \(2^{O(1+b/D)}\) guesses. The remaining contribution
has a bounded-degree representation on \(O(pD)\) vertices. Enforce
the definition of the right auxiliary colours, local factors
and the piece status exactly by bounded-arity tables, using one
OR tree per damaged piece for the disagreement test. All internal
states are unique. Prescribed right colours are still checked, even
against adjacent damaged pieces. Absorb constant factors directly.
Clear each denominator two locally before doing integer arithmetic,
and divide the final sum by \(2^b\) exactly. Invoke [hidden sums,
Corollary 4](hidden-sum.md) on the residual graph. For \(pD<b^{7/8}\)
use monotonicity up to that scale, otherwise the logarithms in
the bound are comparable or better. Add the known twist correction.
This proves (1). \(\square\)

An elementary alternative guesses at most \(2(p-1)\) changes on
the whole tree, in time \({\rm poly}(b)2^{O(p\log(2+b/p))}\).
We use intervals of a walk so a damaged piece has only
two neighbours in the auxiliary order.

**Theorem 2.** For \(1\le D\le b\), the exponent can instead be
taken to be
\[
 O\left(\log(2+b)+p\log(2+b/(Dp))+
        \frac{b^{7/8}+pD}{\sqrt{\log(2+b)}}\right).
 \tag{2}
\]
In particular the \(11/20\) exponent holds on **all** bases through
\(p=O(b/((\log b)^{11/20}\log\log b))\), by setting
\(D=\lceil\sqrt{\log(2+b)}\rceil\).

**Proof.** Take the depth-first tour of the spanning tree, including
the return steps. Each tree edge is used twice, so there are at
most \(4(p-1)\) changes on the walk. Divide the steps into consecutive
intervals of length \(D\), with a possibly shorter last interval.
Mark exactly the intervals containing a change. Guess the set of
marked intervals using the binomial bound on \(O(1+b/D)\) candidates
and at most \(4(p-1)\) marks. Each maximal run of unmarked intervals
has a single colour. Guess these at cost \(O(p)\) bits, rejecting
inconsistent guesses at repeated vertices. The remaining unknown
vertices occur only in marked intervals, hence number \(O(pD)\).
Impose the change OR at every marked interval. Every step lies in
one interval, and a physical vertex occurs only a bounded number
of times. As in Theorem 1 every retained assignment has exactly
one description, even if its weight is zero modulo \(2^p\). Apply
the same residual contraction. \(\square\)

Both proofs carry over when the preferred relation across a
physical edge is a given permutation of the three colours. For
the reverse step use its inverse. A starting colour determines
every value on an unmarked run. The required hypothesis is a
bound on the total number of violated relations in any summand
that survives the precision cutoff, with local bounded-degree
tests for the weights. In the original problem an auxiliary colour
is fixed by the first input even when a factor is dirty.

## A different method on a sparse quotient

**Theorem 3.** Given a partition of the physical graph into
connected pieces of size at most \(3D\) with \(O(1+b/D)\) pieces
and \(O(1)\) distinct neighbours per piece, for \(1\le D\le b^{1/8}\)
an alternative exponent
is
\[
 O\left(\log(2+b)+
       \frac{b^{7/8}+b/D+p\log(2+b/p)}{\sqrt{\log(2+b)}}\right).
 \tag{3}
\]
This covers \(p=O(b/((\log b)^{1/20}\log\log b))\) without an
expansion assumption under this quotient condition, by taking
\(D=\lceil(\log b)^{1/20}\rceil\).

**Proof.** Pack whole pieces into \(O(b^{1/4})\) bins of capacity
\(O(b^{3/4})\) by a greedy scan. For each ordered pair of distinct
bins, list the pieces in the first that have a neighbour in the
second, in public order. Send their root colours and the differences
on all their internal tree edges. Use two bits per root, rejecting
the fourth value. The total list length for roots is \(O(1+b/D)\)
by bounded quotient degree. A nonzero tree difference marks an
actual failed comparison. Its repetition in these lists is bounded
by the quotient degree, so across \(O(b)\) listed edges there
are \(O(p)\) nonzero differences. For a list of length \(m\)
guess the number \(j\) of such positions and encode the index of
their subset in \(\lceil\log_2\binom mj\rceil\) bits, plus one
bit per marked difference. Each decoded state gives an entire
piece colouring by tree propagation. Sources check all listed
states against their local assignments, receivers reconstruct
the adjacent colours, and all right tables and auxiliary rules
are checked at their owners. Any assignment with too many listed
changes to be encoded vanishes at the chosen precision. No check
for a disagreement away from the trees is dropped.

There are \(O(\sqrt b\log b)\) bits of count guesses. Concatenating
lists with those counts fixed bounds the total code length by
\(O(\sqrt b+b/D+p\log(2+b/p))\). A bin sees \(O(b^{3/4}D)\)
incoming bits in the worst case. To keep its degree below
\((b^{7/8})^{9/10}\), pack by the **sum of its own piece sizes
and all neighbouring piece sizes** instead. The total such mass
is \(O(b)\) and every single piece costs \(O(D)\). Then both
the incident lengths and the local enumeration exponent are
\(O(b^{3/4})\). Use one digit per bin on the integral scaled
tables as in [loop interaction, Proposition 6](loop-interaction.md)
and apply the source contraction with the numerator of (3)
as scale. Restore the powers of two and add the parity correction.
This proves (3). \(\square\)

For a concrete family take disjoint connected cubic bipartite
pieces of \(2d\) vertices each and switch one chosen nonbridge
edge per piece cyclically, keeping the left endpoints and sending
each to the next right endpoint. Internal connectivity survives,
and the quotient is a cycle. One may also use a bounded-degree
connected pattern of switches using disjoint nonbridge edges
whose simultaneous deletion leaves each piece connected. The
condition here conflicts with typical uniform matching graphs at
these growing scales by [grouped sliding, Theorem 3](grouped-sliding.md).

## A deterministic verification identity

**Key observation.** The reference equality problem is a conjunction
of local checks indexed by edges of an auxiliary graph on \(s\)
pieces. To test that the predicted edge differences \(d\) are
exactly the gradient of the reference colours \(x\), use
\[
                    \partial^t x=d .
\]
Over the integers, write
\(B=\partial\), a vertex by edge incidence matrix. The identity
\[
   B d=B B^t x,\qquad d^t d=x^t B d
                 \quad\Longleftrightarrow\quad d=B^t x
 \tag{4}
\]
is the squared norm test, with no random error. The left side
uses only \(s\) local sums, a sparse vector and a global integer.
The dense check can use a *different* graph. If a sparse weighted
graph approximates the reference energy to constant factors, it
can certify an upper bound on the actual number of disagreements.
Once this is known, one may sum **exactly** by truncating the
multilinear expansion in local differences. This avoids any need
to approximate the actual contraction or its coefficients. The
algorithm below uses this latter approach directly, without (4).

## Uniform compression without any quotient condition

**Theorem 4.** For all connected cubic bipartite multigraphs the
undecorated paired SAT scalar modulo \(2^p\) can be computed
in polynomial space with exponent
\[
 O\left(\log(2+b)+
 \frac{b^{7/8}+ b/D +pD\log(2+b/(pD))}{\sqrt{\log(2+b)}}\right),
 \qquad 1\le D\le b^{1/8}.                                    \tag{5}
\]
In particular each prescribed twist pattern on every base admits the target time for
\(p=O(b/((\log b)^{1/10}\log\log b))\). In the remainder of
the proof \(p\) means a precision in bits, not a prime.

**Step 1.** Work only on the \(b\) left variables. Make a graph
by drawing the three comparison edges of every right triple,
retaining repetitions and ignoring loops. Its maximum degree is
six and it is connected. Write \(K\) for the number of unequal
comparisons. The valuation table gives \(K\le3(p-1)\) on every
term needed modulo \(2^p\). Split a spanning tree into connected
pieces of size at most \(6D\) with at most \(1+b/D\) roots, as
in Theorem 1. At every vertex take the reference colour of its
piece root. At most \(18pD\) vertices differ from their references
because each nonconstant piece uses at least one unequal comparison.
Hence the reference colouring has at most
\(3p+6\cdot18pD\le111pD\) unequal comparisons.

**Step 2.** Make the weighted comparison graph on the roots by
contracting each piece. Use the spectral sparsifier of
[Batson, Spielman and Srivastava, Theorem 1.1, version 3](https://arxiv.org/abs/0808.0163)
with constant slack in its factors. We need a
graph on \(s\le1+b/D\) roots with \(O(s)\) edges and nonnegative
integer weights such that, on every three-colouring, its number
of unequal comparisons \(W\), counted with weights, satisfies
\[
                   K_{\rm ref}\le W\le C K_{\rm ref}+O(s).
 \tag{6}
\]
Use the sum of the three indicator energies divided by two, and
round weights up. The additive loss \(O(s)\) is avoidable:
round to a multiple of \(1/s\) instead, count in units of
\(1/s\), and compare to scaled integer thresholds. Below we use
this latter convention, with \(W\) written in original units and
additive loss a fixed constant. The next section supplies explicit
bit control for the construction.

Retain only assignments with at most \(18pD\) deviations and
\(W\le111CpD+O(1)\). These tests preserve every needed assignment.
They imply **every retained assignment**, even a zero-weight one,
has \(K\le A pD\) for an absolute constant \(A\), by (6) and
the same endpoint bound in reverse.

**Step 3.** Assign each original right factor to the first
variable in its triple. Use as a baseline its value with all
three colours equal to that variable. Write
\[
        U(x,y,z)=U(x,x,x)+[U(x,y,z)-U(x,x,x)].
\]
Mark uses of the bracket. Only nonconstant triples can be marked,
so the entire expansion is exact through degree \(\lfloor ApD\rfloor\)
on the retained assignments. This is a signed identity *before*
reducing modulo \(2^p\). Truncating independently without the
two tests above would risk large spurious terms. The baseline
uses only local information, and a marked triple reads the actual
two remote colours. No equality has been left unchecked.

**Step 4.** Pack whole pieces into bins of mass \(O(b^{3/4})\).
Charge each piece for its vertices plus its incident sparsifier
edges. The total mass is \(O(b)\); to deal with a possible hub
in the sparsifier split its colour by a binary equality tree into
copies, one per incident edge, and pack these bounded-arity
vertices separately. This creates \(O(s)\) ordinary short wires.
Use one extra table at each sparsifier edge for its integer cost,
also packed separately. Guess the subtotal of the scaled costs
and the number of deviations per bin, checking the two caps on
their sums. These are polynomial-range guesses. Within a bin the
actual colours of all its original vertices are summed, not just
their references. Baselines and all left weights are local.

For each ordered bin pair list every original factor's second
or third leg going from its owner to the other bin. A leg requests
a colour exactly when its factor is marked. Guess the ordered-pair
request counts subject to at most \(2ApD\) requests in total.
For \(j\) requests in a list of \(m\) use
\(\lceil\log_2\binom mj\rceil+2j\) bits for their positions and
replies. Owners enforce the exact marked positions and a total
mark cap, receivers enforce the exact colours. Internal requests
are evaluated locally. Every fixed assignment and expansion term
has exactly one code and set of subtotals, with invalid indices
rejected. Include a local mark subtotal per bin to test the cap.
The aggregate length is \(O(\sqrt b+s+pD\log(2+b/(pD)))\)
by concatenating the ordered lists with their counts fixed.
Every bin has degree and enumeration exponent \(O(b^{3/4})\),
since the original occurrences are bounded. Use the integral
scaling of Theorem 1 and signed digit selection (positive and
negative parts separately, with the global sign restored outside
the Boolean contraction). The count guesses and digit selection
cost \(O(\sqrt b\log b)\) in the exponent. As in (3) this proves
(5), with the parity correction added separately. For the stated
precision choose \(D=\lceil(\log b)^{1/20}\rceil\) for large \(b\).
\(\square\)

## Rational implementation of the graph test

For \(s=1\) use the empty graph. Otherwise ground one vertex
and let \(L=\sum a_i a_i^t\) be the positive definite reduced
Laplacian with unit edge occurrences, \(m\) terms and dimension
\(r=s-1\). Write \(v_i=L^{-1/2}a_i\) for analysis only. Use the
[barrier argument of Batson, Spielman and Srivastava, Lemmas
3.3–3.5](https://arxiv.org/pdf/0808.0163) with potential bounds
\(1/8\) on both sides, lower and upper increments 1 and 2,
starting barriers \(-8r,8r\) and \(16r\) steps. In its notation
the sum of lower thresholds is at least \(1-1/8\), and the sum
of upper thresholds is at most \(1/2+1/8\). Hence one edge has
a gap of at least \(1/(4m)\). Choose a positive multiple of
\(1/(8m)\) inside the interval as the reciprocal of the update.
The selected update preserves the two potential bounds. The final
barriers \(8r,40r\) give (6) with \(C=5\) after division by
\(8r\) and rounding up to a multiple of \(1/s\), adding at most 16.

For explicit bit accounting, the lower threshold is no greater
than \(O(r^2)\). The shifted lower inverse has norm at most \(1/7\),
\(\|v_i\|^2\le1\), and the lower potential increment is at
least \(1/(48r)^2\) by the barrier distances. Thus the reciprocal
grid requires only logarithmically many bits per selected value.
The actual update coefficient is the reciprocal of this rational.
If \(A\) is the current weighted sum of \(a_i a_i^t\), barrier
inverses in the normalized coordinates take the form
\(L^{1/2}(uL-A)^{-1}L^{1/2}\) on the upper side and similarly on
the lower side. Cyclic traces and quadratic forms in \(v_i\)
cancel every square root, including for squared inverses. Compute
these afresh from \(A,L\) by rational elimination. Common denominators
of all updates have polynomial bit length by taking products, and
the determinant bound gives polynomial bit lengths for the inverse
computations. Each rounded weight in original units is at most
\(5m+1\) by a singleton cut. These bounds justify the polynomial
time preprocessing and the polynomial ranges of the bin subtotals.

## A general criterion using local expansion

**Theorem 5.** If a supplied partition as in Step 1 has each
piece internally edge-expanding with parameter \(\eta\in(0,1]\),
then in (5) one may replace \(pD\) by \(p/\eta\), with no restriction
on the number of neighbouring pieces. The reference colour is now
the plurality inside the piece, with deterministic tie breaking.
Indeed every other colour class has at most half the piece, hence
at least \(\eta\) times its size in outgoing edges within the piece.
Summing gives at most \(2K/\eta\) deviations. The remaining Steps
2–4 apply with this new threshold. Computing the reference is local.

The same proof applies to other constant-arity, bounded-occurrence
spin sums over a fixed alphabet. Each weight is scaled to integer
form using prescribed polynomial-bit denominators, with every
global summand integral before scaling. Assume the comparison graph
is formed by pairs of arguments of the local tables, and every
summand not divisible by the requested modulus has at most \(k\)
unequal comparisons. Use a complete graph on each table's arguments
so that constant-colour evaluation suffices at unmarked sites.
Steps 1–4 use \(k+1\) in place of \(p\), with altered constants.
No positivity of the correction weights is required. For a disconnected
comparison graph, process its connected components separately assuming
the same integrality and comparison bound for each. Alternatively use
the single connected statement above.

## Why the filter cannot just be dropped

For \(b\ge4\) use triples \((i,i+1,i+2)\) cyclically, owned
by \(i\). The three uniform colours contribute
\(545^b+(-193)^b+34^b\) to the twist average. Every nonconstant
colouring has at least three mixed triples: there are at least
two transitions along the cycle and each transition affects two
successive triples. Each mixed triple has net valuation at least
two by the table. Therefore the average is \(2\bmod4\) for
**every even** \(b\). The twist correction is zero at this precision.

By contrast the degree-zero *unfiltered* expansion is
\((545-193+34)^b=386^b\), which is \(0\bmod4\).
More strongly the degree-\(j\) coefficient is divisible by
\(2^{\max(0,b-3j)}\). For each chosen set of \(j\) brackets,
at least \(b-3j\) variables are outside their union and sum
independently to 386 each. The rest have integral product:
each \(h\) among the owners contributes its own denominator two,
and either baseline or actual weight with that owner is even.
Consequently **even the sum through degree**
\(\lfloor(b-2)/3\rfloor\) gives the wrong answer modulo four.
The test in Theorem 4 changes the order of operations: filter the
physical summands and only then distribute the signed correction.
This is an infinite obstruction to truncation at a fixed baseline,
including when only the second bit is desired.

## Verification

The table actually gives the sharper \(K\le p-1\). Subtract
one third per \(h\) incidence from the valuation at each right
triple. The result dominates its number of unequal pairs in all ten
cases, including \(fgh\) with three unequal pairs. Summing accounts
exactly for the left denominators. Run
`python -B experiments/phase_bins.py` to reproduce the
[integer and rational tests](../results/phase_bins.json). The
program constructs the barrier updates with exact arithmetic. For
small examples it checks all root colourings and uses their maximum
rounded distortion to tighten (6). It compares the signed expansion
against every direct three-colour summand, checks retained and
omitted terms at nine precisions, and tests additional paired
thresholds. The two smallest examples are also compared directly
against variable elimination on the undecorated SAT clauses.
The tests do not implement the asymptotic Boolean contraction.
