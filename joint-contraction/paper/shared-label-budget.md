# How many group bits can a shared column carry?

We study the packet interface on the original subdivided SAT incidence
graph. The packing is chosen after seeing the graph. We allow arbitrary
correlations between the coordinates of a full label. All logarithms
are binary. The packet hypotheses come from the
[packing lemma](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
(lines 114–171), with its specific sufficient stock assumptions
removed. The question is whether more general layouts can improve
the [joint contraction estimate](joint-contraction.md).
Theorems 3–5 describe the general and structured cases. The first sections give intuition,
and only the binary instance of the type estimate is needed for
the expansion step. This is a research note outside the Lean library.

## The entropy increment under a partial exchange

Write \(X,Y\) for the full labels on a uniform real incidence, at
the row and column respectively. Each variable-clause incidence
of the original formula has its own equality column with a single
word \(Y\) at its two ends. Let \(P\) be the law of \((X,Y)\),
and \(Q\) the completed slot law. The source packet convention
implies \(P\le cQ\) when the total slot count is at most \(cM\)
for \(M\) real incidences. The completed law is invariant under
exchanging the two symbols on any set of coordinates.

Given a set \(S\) of already read coordinates and a new coordinate
\(i\), set \(U=X_S,V=Y_S\). Under \(Q\) the distribution of
\((U,V,X_i)\) equals that of \((U,V,Y_i)\). In particular, writing
\(H\) for entropy under \(Q\),
\[
    H(X_i\mid U)=H(Y_i\mid U),\qquad
    H(X_i\mid V)=H(Y_i\mid V).
\]
These identities need not hold under \(P\). The distinction matters
when using expansion of the **real** graph to exclude a nearly
deterministic prediction.

For any order of the coordinates let \(S_i\) be the preceding set.
The completed labels satisfy
\[
 \sum_i H_Q(X_i\mid X_{S_i})=H_Q(X)\le\log(cM).
\]
Consequently even the actual received labels have
\[
 \sum_i H_P(Y_i\mid X_{S_i})\le c\log(cM),\qquad
 \sum_i H_P(X_i\mid Y_{S_i})\le c\log(cM).                       \tag{1}
\]
Indeed a conditional distribution taken from \(Q\) is a valid
predictor on the support of \(P\). Its nonnegative log loss has
expectation at most \(c\) times its expectation under \(Q\), and
conditional entropy is the minimal expected log loss. The second
inequality uses the other endpoint. Both are valid for every
permutation of the coordinates.

In particular even if the full row label distinguishes the individual
owners, for a random prefix with at most \(s\) coordinates one can
force that prefix to have at most \(r^s\) possible values. The
natural count of list predictors indexed by prefixes is then still
small when \(s\log r\) is somewhat below \(\log M\). For longer
prefixes, counting the predictors directly no longer works.

## A support bound for a single balanced partition

Let all row owners be cubic, with \(n\) variables and \(n\) clauses.
Then \(M=6n\). Let \(U\) be any function of the row label. Take the
joint law on \(U\) at the two ends of a uniform original occurrence,
distinguishing clause and variable sides. Write \(Z_1,Z_2\) for
these two values and \(Z\) for their uniform mixture. The word
of their shared equality column is \(Y\). For any coordinate set
\(S\), information shared via that word gives
\[
   H(Y_S) \le I(Z_1;Z_2)+H(Y_S\mid Z_1)+H(Y_S\mid Z_2).
\]
This follows by expanding the right-hand side minus the left as
\(I(Z_1;Z_2\mid Y_S)+H(Y_S\mid Z_1,Z_2)\).

For a random union of three disjoint matchings there is, with high
probability, an upper bound \(I(Z_1;Z_2)\le
(H(Z_1)+H(Z_2))/3+o(1)\) simultaneously over all labelings with
at most \(n^{1/4}\) symbols. To see this, start with independent
uniform perfect matchings. For two fixed lists of labels with
given marginal laws, any one joint type has probability at most
\((n+1)^{O(n^{1/2})}2^{-nI}\), by multinomial counting. For
the average type of three matchings use convexity of mutual
information with fixed marginals. There are at most
\((n+1)^{O(n^{1/2})}\) type triples and at most
\(2^{n(H(Z_1)+H(Z_2))}\) labelings for fixed marginals.
Sum over marginals and take error \(n^{-1/4}\). The failure
probability tends to zero. Conditioning on simplicity preserves
the result by the positive probability estimate of
[top annulus, Section 9](top-annulus.md). In particular
\[
         H(Y_S)\le \tfrac23 H(U)+2 H(Y_S\mid U)+o(1).         \tag{2}
\]

## Exact exchange symmetry gives polynomial entropy growth

Assume first that the real law itself is exchange invariant,
as happens with full slots. For a subset \(S\) put
\(f(S)=H(X_S)=H(Y_S)\). Using \(U=X_S\) in (2),
\[
 H(Y_S\mid X_S)\ge f(S)/6-o(1)
       \quad\text{when}\quad r^{|S|}\le n^{1/4}.
\]
If \(A,B\) partition \(S\), the mixed word \(X_A Y_B\) has
entropy \(f(S)\), and the complementary word does too. In particular
\[
 H(Y_B\mid X_S)\le f(S)-f(A),\qquad
 H(Y_A\mid X_S)\le f(S)-f(B).
\]
It follows that
\[
             (2-1/6)f(S)\ge f(A)+f(B)-o(1).                 \tag{3}
\]
In the balanced case, doubling the coordinate count increases
entropy by at least a factor \(12/11\) up to the additive error.

The same lower bound on conditional entropy for a predicted
**single** coordinate would suffice to get linear growth. However
\(X_S\) may contain information about several neighbors at once.
This makes the use of an entire set \(S\) in (2) essential.

## Filling gaps by a real-edge entropy inequality

The support cutoff can be relaxed using an upper bound on the
number of distinct realized row words, rather than on the number
of formally possible words. For the following result assume that
the number of distinct real row words is at most \(n^{1/4}\).
This is true of the standard schedule, and can still hold far
beyond it if words are highly correlated.

Put \(f(S)=H_Q(X_S)\) and \(g(S)=H_P(Y_S)\). For a split
\(S=A\sqcup B\), cross-entropy domination gives
\[
   H_P(Y_S\mid X_S)\le c(2f(S)-f(A)-f(B)).
\]
The reverse conditional entropy obeys the very same bound.
Consequently, if \(e(S)=2f(S)-f(A)-f(B)\), then
\[
       g(S)\le\tfrac23 (g(S)+ce(S))+2ce(S)+o(1)
       \quad\Longrightarrow\quad g(S)\le 8ce(S)+o(1).          \tag{4}
\]
This holds for every split, and does not require the padded
labels themselves to be balanced.

### Removing the unused entropy of the filler words

Let \(R\) be the law obtained by independently swapping coordinates
of a random **real** incidence. Projection to \(S\) commutes with
this averaging. The projected law \(R_S\) is uniform on each orbit,
so
\[
  H(R_S)-H(P_S)=D(P_S\Vert R_S)
    \le D(P_S\Vert Q_S)\le \log c.
\]
There is no guarantee that \(P\le cR\) pointwise. Instead use a
random mask \(B\subseteq S\) and let \(A=S\setminus B\).
The mixed endpoint is \(Z=X_A Y_B\), with the positions of the
members of the two parts retained. Conditional on the mask, its
entropy is at least \(H_P(X_A)+H_P(Y_B\mid X_S)\), averaged over
the mask. The last conditional entropy averages to at least half
of \(H_P(Y_S\mid X_S)\), by subadditivity for complementary
masks. The same bound with roles reversed follows by taking
the complementary mask. Thus for \(f_R(S)=H_R(X_S)\),
\[
 f_R(S)\ge {\mathbb E}_A H_P(X_A)+\tfrac12 H_P(Y_S\mid X_S).
\]

There is also a converse comparison up to a constant factor, since
\(f_R(S)\le H(R_S)\le H_P(X_S)+H_P(Y_S)+\log c\). We will
use a different argument below that charges the description of the
packet list only once.

## A description bound with unrestricted row support

Here is a way to dispense with the alphabet cutoff in (2). Each
matching is regarded as a bijection between two numbered sets of
size \(n\). A candidate packet list fixes the completed distribution
\(Q\) before any row labels need to be specified. Let \(\mathcal D\)
be a finite menu of \(D\) pairs of such lists and projections \(S\).
The list need only give the unordered symbol pairs for each packet,
with repetitions. The graph can determine which menu entry to use.

**Lemma 1.** With failure probability at most \(2^{-t}\) for three
independent uniform matchings, every realized entry satisfies
\[
 H_P(X_S)\le 3{\mathbb E}_P[-\log Q(Y_S\mid X_S)
                         -\log Q(X_S\mid Y_S)]+C,\qquad
 C=3\log e+3+2\log c+(\log D+t)/n.                            \tag{5}
\]
There is no restriction on the size of the row alphabet.

**Proof.** Abbreviate the projected variables by \(X,Y\). For each
menu entry put \(q=Q_X=Q_Y\). Pay for the row labels with the
product law \(q^{\otimes 2n}\). For given row labels let \(d_z\) be
the number of vertices of label \(z\) on the destination side.
From a source with label \(x\) use the following subprobability on
individual destinations of label \(z\):
\[
            \frac{1}{d_z}\sum_y Q(y\mid x)Q(z\mid y).
\]
Use the forward and reverse conditionals in that order. Draw the
destinations independently, discarding non-bijections. Do this for
all three matchings. Combine the forward and backward products by
geometric mean, which still has mass at most one by Cauchy–Schwarz.
Sum over row labels and mix uniformly over the menu. For a uniform
matching triple the resulting mass at the triple is at most
\(2^t/(n!)^3\) except with probability \(2^{-t}\).

On a realized graph the actual column word occurs in the kernel sum
in **both** directions. Write \(h={\mathbb E}_P[-\log q(X)]\),
\(d={\mathbb E}_P[-\log Q(Y\mid X)-\log Q(X\mid Y)]\),
and let \(h_0\) be the mean of the empirical row entropies on the
two sides. The negative logarithm of the mass is at most
\[
             \log D+2nh+3nd+3n(\log n-h_0).
\]
Indeed the two directions together use each incidence once in
each conditional and the geometric mean halves the cost. Also
\(h_0\ge H_P(X)-1\). Using
\(\log n!\ge n\log n-n\log e\) gives
\[
 H_P(X)\le 3d+C-2\log c+2D_{\rm KL}(P_X\Vert q).
\]
The divergence is at most \(\log c\) by domination. This proves
(5). The row label cost pays for two vertex lists, while the
destination saving applies to three matchings. This difference is
essential. \(\square\)

For fixed \(a,r,c\), with \(J=\lfloor cM/2^a\rfloor\), one may use
\[
        \log D\le a+\log(J+1)+2aJ\log r.
\]
In particular the menu penalty per vertex vanishes when
\(a\log r=o(2^a)\), \(c=O(1)\) and \(a=O(\log n)\).
Take \(t=\sqrt n\) and condition on simplicity as above.

## Relative loss survives arbitrary padding

The next argument works for the actual completed slot law, even
when some orbits contain just one real edge. We assume \(c\le3\),
\(b=\log r\ge1024\), \((\log(100cMD)+t)/n\le1\), \(n\) sufficiently
large. The balance assumption on real row symbols is
\(\max_x P(X_i=x)\le3/r\). For a nonempty \(S\) write
\[
 i(x)=-\log q(x),\quad j(x,y)=-\log Q_S(x,y),\qquad
 d(x,y)=2j(x,y)-i(x)-i(y).
\]
Here and below the arguments of these functions are projected to
\(S\). Thus \(d\) is the sum of the two conditional losses, and
\(|i(x)-i(y)|\le d(x,y)\).

**Lemma 2.** Simultaneously for every realized list and nonempty
projection, with high probability over the graph,
\[
 P\{i(X)\ge b/2,\ d(X,Y)\ge i(X)/10000\}\ \ge 10^{-5}.         \tag{6}
\]

**Proof.** At most \(2^{b/2}\) labels have \(i<b/2\), hence
their total real mass is at most \(3\,2^{-b/2}\). Suppose (6)
fails. Outside a set of at most \(\delta=2\cdot10^{-5}\) of
real incidences, \(i\ge b/2\) and \(d<i/10000\). Call these
incidences good. On an original edge with two good incidences
the endpoint informations differ by a factor at most
\(\rho=10001/9999\), using the shared column. The fraction of
edges failing this comparison is at most \(2\delta\).

We use the following elementary expansion property. For every
set of vertices of fractional size \(p\) between \(1/10\) and
\(9/10\) in the union of the two sides, the fraction of edges
crossing the set exceeds \(1/100\). Indeed otherwise the two
binary marginal probabilities differ by at most \(1/100\), so
both are in \([.095,.905]\). Each conditional entropy is at
most the binary entropy of \(1/100\), by decoding by the other
endpoint. Thus \(I\ge (H_1+H_2)/2-H_2^{\rm bin}(.01)\),
contradicting the simultaneous type bound above since
\(H_2^{\rm bin}(.095)/3>H_2^{\rm bin}(.01)\).

Let \(T\) be a median row information. Starting at \(T\), grow
the sublevel set by multiplying the threshold by \(\rho\).
Until the set exceeds mass \(9/10\), it gains at least
\((.01-2\delta)/2\) per step, since every newly reached vertex
accounts for at most three edges. The same holds for the
superlevel sets by division. After 81 steps in each direction,
more than \(80\%\) of vertices have information in
\([.98T,1.02T]\) since \(\rho^{81}<1.02\). Take the median
to be an attained value, so \(T\ge b/2\).

Choose a threshold \(K\) among \(T(1.1+.005l)\),
\(0\le l<100\). An edge with two good incidences straddles
at most one threshold, since \((\rho-1)1.6<.005\).
Thus some \(K\) cuts at most one percent of all edges with
two good incidences, measured relative to all edges. Replace
every row label above \(K\) by a single new symbol \(*\).
Put \(u(x)=i(x)\) on retained labels and \(u(*)=0\), and
write \(U\) for the mean of \(u\) over rows. Then
\(U\ge .8\cdot .98T\).

Repeat the coding argument of Lemma 1, allowing \(100cM\)
choices of median and threshold per entry. Use the row
subprobability \(w(x)=2^{-u(x)-1}\), including the dummy.
The two-step kernel on retained labels is now restricted to
retained destinations, and is zero on a dummy source. Mix
it half and half with \(w\) before dividing by the destination
counts. Thus an edge with two retained good incidences costs
at most \(1+2K/10000\) bits in either direction before the
destination count. An edge with two dummy labels costs at most
2 bits. All others cost at most \(2+K\), and their fraction
is at most \(.01+2\delta\). The mean kernel cost \(d'\) is
therefore at most \(2+.011K\). The empirical entropy on each
side is at least the corresponding mean of \(u\) minus
\(\log(2c)\), since each retained frequency is at most
\(2c q(x)\) on that side. Consequently the same mass comparison
as in (5), now with row cost \(2n(U+1)\), forces
\[
       U\le 2+3d'+3\log(2c)+3\log e+1
         <22+.053T.
\]
This contradicts the lower bound on \(U\). The comparison
fails with probability at most \(2^{-t}\), in addition to
the failure probability for expansion. Take \(t=\sqrt n\).
\(\square\)

**Theorem 3 (a polynomial cost for correlated labels).** Under the
conditions of Lemma 2, with \(b\ge 2^{22}\), with high probability, simultaneously for
all legal lists and layouts,
\[
 1+\frac{\log(cM)}{b}\ \ge\
      2^{\,\eta\lfloor\log a\rfloor},\qquad \eta=10^{-11}.    \tag{7}
\]
The small exponent is explicit. In particular
\(b\,a^\eta=O(\log M)\), even with arbitrary unused slots up
to the stated factor. No upper bound on the number of distinct
realized labels was imposed.

**Proof.** Define
\[
 F(S)={\mathbb E}_Q\log(1+i(X)/b),\qquad i(X)=-\log Q_X(X_S)
\]
where the marginal is projected to \(S\). Fix any split \(A,B\)
of \(S\). For an outcome \((x,y)\), add the four losses
\[
 -\log Q(y_B\mid x_A),\quad -\log Q(y_A\mid x_B),\quad
 -\log Q(x_B\mid y_A),\quad -\log Q(x_A\mid y_B)
\]
and call the sum \(R_0\). The first two predictors give a
normalized product distribution on \(y\) for fixed \(x\),
and the last two do the same in reverse. For either product
the chance under \(Q\) of beating the true conditional loss
by more than \(l\) bits is at most \(2^{-l}\) by summation.
Use \(l=24\). By (6) and \(P\le3Q\), with \(Q\)-probability
at least \(10^{-5}/3-2^{-23}>3\cdot10^{-6}\), we have
\(i(x)\ge b/2,\ d\ge i(x)/10000,\ R_0\ge d-48\ge 3d/4\).
Also \(j\le i(x)+d\). On this event
\[
          \frac{R_0}{b+j}\ge\frac{3d/4}{3i(x)+d}
                       \ge \frac{3}{120004}.
\]
Each loss is an information increment \(v-u\) along a
projection to a mixed word, with \(u\le v\le j\).
Its contribution divided by \(b+j\) is bounded above by
\(\log((b+v)/(b+u))\). Under \(Q\) every mixed word has
exactly the law of \(X_S\). Adding the four expectations gives
\[
     2(2F(S)-F(A)-F(B))\ge 3\cdot10^{-6}\frac{3}{120004}
                            \ge 4\eta .
\]
Use a balanced binary tree on \(2^{\lfloor\log a\rfloor}\)
coordinates. Every level gains at least \(\eta\), starting
from nonnegative leaves. Monotonicity and the completed
slot count give \(F([a])\le\log(1+\log(cM)/b)\). This proves
(7). \(\square\)

### Consequence and gap

Write \(R=\log M\). With \(a=\Theta(u)\), the old second solver
uses \(v=\Theta(b)\) and charges \(O(M/\sqrt{ub})\) in the
exponent apart from other costs. Improving this expression to the
\(11/20\) target requires \(ab=\Omega(R^{11/10})\).
Theorem 3 only forces \(a=\Omega(R^{1/(10(1-\eta))})\)
in that regime. In particular \(a=R^{1/2}, b=R^{3/5}\)
up to rounding passes (7), although it fails the old stock test.
Theorem 3 rules out bounded information overhead as the number
of coordinates grows when \(b=\Theta(R)\). It gives no time
lower bound for computing the scalar.

### Finite checks

Run `python -B experiments/shared_label_budget.py` from the research root.
The [rational checks](../results/shared_label_budget.json) integrate
over 199,152 combinations of two label lists and three matchings
on three vertices per side, by cubing the one-matching sum inside
each label-list term. They check forward and backward masses
separately, sufficient for their geometric mean. Three packet
examples give 474 mixed-outcome tests and 1,456 conditional tail
tests. The arithmetic checks include the binary entropy comparison
after clearing denominators.

On \(K_{3,3}\) give every row word 000 and one column word 111,
with all others 000. Two diagonal packets and two off-diagonal
packets suffice, with \(c=32/18\). The ratio of real to
symmetrized real mass at \((000,111)\) is eight. This example
tests domination only. The proof of (7) uses the completed law
throughout.

## Linear checks cost a full factor of the coordinate count

There is a much sharper conclusion for a structured class. Let the
symbol set be \(\mathbb F_2^b\) and use the same bound \(3/2^b\)
on real row symbol probabilities. Assume only the elementary
expansion property in the proof of Lemma 2, with no menu hypothesis.
Let \(C\) be an affine subspace containing all real row words, of
codimension \(k\) in \((\mathbb F_2^b)^a\). There is no code
assumption on column words. Alphabet permutations can be chosen
separately in each coordinate, applied consistently at the two ends.

**Theorem 4.** With a factor \(c\) of available slots,
\[
       k\ \le\ 2a+200b\log c.                                 \tag{8}
\]
In particular a linear label generator using \(O(\log M)\) input
bits forces \(ab=O(\log M)\) for \(c\le3\). The same holds if all
real words are drawn from a union of at most \(2^h\) cosets of
one code, replacing \(\log c\) by \(\log c+h\) in (8), when
\(h=O(1)\). For the implication about generators use \(a\le
\log(cM)\) and \(b\le\log(3M)\) by balance.

**Proof.** Write the check map as
\(T(x)=\sum_i T_i(x_i)\), with full row rank \(k\).
In an occupied packet with endpoint symbols \(x_i,y_i\), changing
slot bits adds an arbitrary subset sum of vectors
\(v_i=T_i(x_i+y_i)\) to the row syndrome. If their rank is \(d\),
each attained syndrome occurs on exactly \(2^{a-d}\) slots.
With at most \(2^h\) allowed syndromes, a packet holding \(m_p>0\)
real incidences satisfies \(2^d m_p\le 2^{a+h}\).
Thus on the uniform real incidence
\[
       {\mathbb E}_P 2^d\le c2^h,\qquad
       {\mathbb E}_P d\le \log c+h.                            \tag{9}
\]
Nothing has been assumed about the distribution of unused positions.

Fix any order. Let \(V_i\) be the sum of the images of the preceding
maps, and \(D_i\) the map \(T_i\) modulo \(V_i\). Write
\(k_i=\operatorname{rank}D_i\), so \(\sum_i k_i=k\).
Each time \(D_i(X_i)\ne D_i(Y_i)\), the vector \(v_i\) lies
outside the span of its predecessors. Hence the number of such
discrepancies on the incidence is at most \(d\).

If \(k_i\ge3\), each row value of \(D_i(X_i)\) has mass at most
\(3\cdot 2^{-k_i}\le3/8\). Greedily accumulate whole fibers
until their union reaches mass \(1/10\). It has mass at most
\(1/10+3/8<9/10\), so more than \(1/100\) of original edges
cross it. The shared column value \(D_i(Y_i)\) cannot agree
with both row values there. At least \(1/200\) of real incidences
therefore have a discrepancy at \(i\). By (9) at most
\(200(\log c+h)\) coordinates have \(k_i\ge3\); charge \(b\)
for each of these and two for all others. This proves the claim.
\(\square\)

The dimension in (8) concerns an affine hull, not the logarithm
of the number of row words. A small nonlinear set can span the
entire ambient space.

## Nonlinear prediction of individual symbol classes

**Theorem 5.** Fix any order and functions \(g_i\) of a single
symbol. Suppose that \(m\) of the variables \(g_i(X_i)\) have
no atom larger than \(3/8\). Let \(W\) denote any auxiliary
message about a real incidence, with entropy \(H_P(W)\).
For arbitrary predictors \(f_i(X_{<i},W)\) let \(\epsilon_i\)
be their real error probabilities on \(g_i(X_i)\). Then
\[
   m/200\ \le\ \log c+H_P(W)+
             \sum_i H_2^{\rm bin}(\min\{\epsilon_i,1/2\}).
                                                                  \tag{10}
\]
Predictors are required only at those \(m\) positions, which are
also the indices of the sum. In particular the number of positions
with exact deterministic reuse is \(O(1)\) at constant overhead
and constant advice entropy. This covers even a single balanced
bit reused at each such position.

**Proof.** Write \(P_0\) for the packet index, \(B\) for the
slot address and \(E_i\) for a predictor error bit. The real
incidence is determined by the occupied pair \((P_0,B)\), which
has entropy \(\log M\). Condition on \(P_0,W,E\), and expose the
slot bits in order. At a predicted position with unequal
\(g_i(X_i),g_i(Y_i)\), the previous bits already give the
row prefix. The two possible values of the current class are
known. If the predicted value equals one of them, the error bit
determines the slot bit. If it equals neither, one needs extra
information. To handle this case take the error bit instead to
mean a wrong **orientation**: choose the unique matching bit if
one exists, choosing zero on a tie or no match. Record zero at
positions of equal classes, where we always send the slot bit.
The probability of a wrong orientation is at most \(\epsilon_i\).
When \(\epsilon_i\le1/2\) its entropy is therefore at most
\(H_2^{\rm bin}(\epsilon_i)\). For larger errors use one bit.

The entropy of all remaining slot bits, by the chain rule, is at
most \(a\) minus the expected number of predicted positions with
unequal classes. The packet index costs at most \(\log(cM)-a\).
The expansion argument of Theorem 4 gives at least \(m/200\)
expected unequal classes. Comparing the resulting description
length to \(\log M\) gives (10).
\(\square\)

**Corollary 6.** Suppose some \(s\) coordinates determine the
remaining \(a-s\) coordinates by arbitrary functions on the set
of realized row words. For \(r\ge8\) put these \(s\) first and
apply (10) to all other positions with the identity classes.
Then \(a-s\le200\log c\), in particular at most 316 for \(c\le3\).
This rules out systematic nonlinear codes of dimension
\(s=O(\log M/b)\) as well as affine generation for achieving
\(ab=\Omega((\log M)^{11/10})\). A short external seed need not
be recoverable from a short prefix of coordinates. On the other
hand, if the row labels can be generated from such a seed, then
every small subset of coordinates must leave almost all other
coordinates individually unpredictable in the sense of (10).

The rational test script also verifies the syndrome fibers and
the rank charge on all \(4^6\) linear maps from three two-bit
symbols to a two-bit syndrome, with all \(4^3\) possible difference
words. It decodes 9,216 addresses for three ternary coordinates,
including predictions matching neither endpoint. These are
finite implementation checks, not proofs of the asymptotic claims.
