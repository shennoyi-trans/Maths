# How much coordination does a prefix layout need?

We use the [two-sided contraction and prefix stock test](column-bridge.md).
Write \(M=6n\) for the number of real slots needed by a cubic
bipartite SAT incidence graph after subdivision, \(L=2^a\) for
the packet length and \(u\le a\) for the number of active bits.
At a row owner \(v\) write \(X_v\) for the word of group names.
At the column for occurrence \(e=vw\) write \(Y_e\) for its
single word, used at both ends. The real symbol load is at most
\(3/r\) of all incidences on each side, \(r=2^b\). All logarithms
are binary. We allow \(cM\) slots including padding.

The main deterministic test is Theorem 6. Theorem 7 and
Corollary 8 apply it to randomized row generation on a fixed
graph. Propositions 1–2 and Theorem 3 are separate simpler
cases. Here a successful layout always refers to the *prefix*
rule: at each packet and each previous address prefix, the
current bit orients a fixed symbol pair, and its two descendants
may choose different pairs at the next step.

## Independent column seeds with arbitrary row processing

The first temptation is to give each edge an independent word and
let a vertex use all its incident words jointly. This solves the
problem that two adjacent vertices would otherwise have independent
seeds. It creates a second constraint at the middle vertex of a
two-edge path.

**Proposition 1.** Suppose the column words are sampled independently
with the same arbitrary law, with arbitrary dependence within each
word. After sampling, the row words and the entire layout can be
chosen by any procedure, including a global search. Put
\(J=\lfloor cM/2^a\rfloor\). If \(s\le u,\ b\ge128\) and
\(sb\ge128c\log(cM)\), the probability of any balanced prefix
layout is at most
\[
       s(J+1)2^{2b(2^s-1)J-nb/8}.                             \tag{1}
\]

**Proof.** Fix a potential list of packets down to depth \(s\).
The completed slot law predicts the next row symbol from the
earlier column symbols at the same cost as predicting the next
column symbol. This follows by flipping the current slot bit.
Hence over all \(s\) positions its total expected log loss under
the real incidence law is at most \(c\log(cM)\). For a realized
layout at least one position has mean loss at most \(b/128\).
Keep the predicted symbols of probability at least \(2^{-b/8}\)
on the list of each column, empty on null prefixes. The lists
have size at most \(r^{1/8}\) and miss at most \(1/16\) of
incidences.

On a fixed vertex side of size \(n\), choose two distinct ports
at every vertex in advance. The chance for a uniform vertex on
that side to have either list miss is at most \(6/16\) by
counting all bad incidences. At most \(r^{5/8}\) symbols have
list probability greater than \(r^{-1/2}\) under the fixed
column law. Their total real mass on that side is at most
\(6r^{-3/8}\). Hence at least half the vertices have a common
nonpopular candidate on their two lists. For a fixed menu entry
and position, the chance for one vertex is at most \(r^{-3/8}\)
by conditioning on the first column. These events are independent
across this side because the columns are distinct. The tail is
at most \(2^{n-3bn/16}\le2^{-bn/8}\). Counting all lists and
positions gives (1). The argument does not require the row
processing to be local. \(\square\)

## Going beyond independent endpoints

There is a useful local obstruction even when *both* types of
words are correlated. View the subdivided graph as a graph on
owners of two kinds. At the next position, write \(A_v\) for
the symbol of any owner, and \(H_v\) for its earlier word.
In a fully occupied tree the law on a uniform incidence obeys
\[
 {\cal L}(A_v,A_w\mid H_v,H_w)=
 {\cal L}(A_w,A_v\mid H_v,H_w).
\]
In particular for either endpoint the conditional law of
its neighbor's symbol given its own history equals that of
its own symbol. This is stronger than predictability from a
neighbor. The following tests also allow empty slots.

### Fresh randomness across a separator

Consider one fixed incidence in a probabilistic generator. Suppose
the seeds determining its two words have a common part \(C\)
and conditionally independent private parts. Assume that the
marginal word pair has the exact prefix symmetry displayed above.
Then
\[
  H(A_v\mid H_v,C)\ \le\ H(A_v\mid H_v,H_w)
       =H(A_w\mid H_v,H_w)\ \le\ H(A_w\mid H_w).
\]
The first inequality follows by conditioning on \(C\) and using
conditional independence. For a later block, exact prefix symmetry
at each step need not imply symmetry under exchanging that block.

**A separator test for independent seeds on incident edges.** Suppose
row labels use only independent seeds on their three original
occurrences and independent private randomness. They can be arbitrary
nonlinear functions of these inputs. The shared column can use both
row neighborhoods. Assume for each incidence the same pair law on
the two words, with prefix symmetry and column symbol entropy at
least \(b_0\) in each coordinate. The following proof computes
the information cost conditional on a single shared seed.

**Proof.** Let \(H_v,H_w\) be the earlier row prefixes at the
ends of an original edge. Write \(B\) for the current column
symbol, and \(A_v,A_w\) for the current row symbols. Put
\(h_i=H(A_v\mid H_v)=H(B\mid H_v)\); the same holds at \(w\).
Let \(C\) be the seed shared by these two rows. For simple
graphs the remaining inputs are independent. Then
\[
 H(B\mid C)\le H(B\mid H_v,C)+H(B\mid H_w,C)
              \le 2h_i
\]
by the conditional mutual information identity and the independence
of \(H_v,H_w\) given \(C\). This alone does not constrain the
column, which can just be a function of its edge seed.

There is a stronger argument by selecting an arbitrary subsequence
of positions. For a position \(i\) and any fixed subset \(S\)
of earlier indices, the exact symmetry implies
\[
   I(B_i;A_S)=I(A_i;A_S),\qquad
   I(A_i;B_S)=I(B_i;B_S).
\]
It is essential that both identities hold. High information
about \(B_i\) in the past of one row forces the same prediction
of the current row symbol, and the reverse prediction can be
used at each of the other columns.

In particular for a fixed row of degree three, write its three
independent edge seeds as \(C_1,C_2,C_3\). Let \(S\) be any
subsequence, and denote the entropies of the row and column
subwords by \(f(S),g(S)\), respectively. Write
\(h_i^S=H(A_i\mid A_{S\cap[0,i)})\). For a single position
\(j>\max S\), seed independence implies
\[
  2b_0 \le \sum_{e=1}^3 H(A_j\mid C_e)
        \le 3H(B_j\mid B_S)+\sum_{e=1}^3 H(B_{e,S}\mid C_e)
        \le 3H(B_j\mid B_S)+6f(S).
\]
The first inequality follows from \(\sum_e I(A_j;C_e)\le
H(A_j)\), and the last uses \(H(B_{e,i}\mid C_e)\le2h_i^S\).

**Proposition 2.** Under the identical pair law and independence
assumptions of this separator test, put \(f=f([u]),g=g([u])\).
For every \(p\in(0,1]\),
\[
                 2b_0/3\le g/(pu)+2pf .                      \tag{2}
\]
Consequently if \(f,g\le F\) then \(F\ge b_0\sqrt{u/18}\).

**Proof.** Include each earlier coordinate independently at rate
\(p\) in \(S\) for the bound on \(A_j\). Charge the last term
using the **full** prefix at each earlier \(i\), which is allowed
because \(H(B_{e,i}\mid C_e)\) does not depend on \(S\).
Its expectation is at most \(6pf\). The sum over all \(j\) of
the expected \(H(B_j\mid B_S)\) is at most \(g/p\), by the chain
rule on one random subsequence and independence of the current
inclusion bit. Divide by \(3u\), then take \(p=1/\sqrt{2u}\).
\(\square\)

## Random thinning at several scales

**Theorem 3.** In the same model with a simple cubic graph,
for any positive integer \(k\) and \(u\ge2\),
\[
   f \ge \frac{(1-e^{-1})u b_0}{3^{k+1}u^{1/k}}.             \tag{3}
\]
Taking \(k=\lceil\sqrt{\log_3 u}\rceil\) loses only
\(2^{O(\sqrt{\log u})}\) relative to linear growth.
In particular \(f=O(\log M)\) is impossible at \(u=\Theta(
\sqrt{\log M})\), \(b_0=\Theta((\log M)^{3/5})\).

**Proof.** Let \(F(p),G(p)\) be the expected row and column
subword entropies on a Bernoulli-\(p\) subset of coordinates.
The joint entropy of the two subwords on a fixed set \(S\)
is at most \(2f(S)\) by revealing both symbols in the natural
order. Conditional on the earlier selected row symbols, the
two current symbols have the same law. Hence \(G(p)\le2F(p)\).

Choose \(0<p\le q\le1\). Sample \(S\) at rate \(q\), and thin
it independently to \(T\) at relative rate \(p/q\). For any
specific choice of these sets and one edge \(e\) at the row,
\[
 H(A_T\mid C_e)
   \le H(B_{e,S}\mid C_e)+
        \sum_{j\in T} H(A_j\mid B_{e,S\cap[0,j)})
   \le 2\sum_{i\in S}h_i+
        \sum_{j\in T} H(B_{e,j}\mid B_{e,S\cap[0,j)}).
\]
Here \(h_i\) always uses the full earlier row prefix. In the
last sum it is crucial that the predictor can see the **larger**
set, even for the symbols selected in the smaller set. Average
over the thinning first. The last sum costs exactly
\((p/q)G(q)\) after both averages. Sum over the three seeds
and use independence as in Proposition 2, now for the whole
random subword. This gives
\[
     2F(p)\le 6q f+3(p/q)G(q),\qquad
     F(p)/p\le 3(q/p)f+3F(q)/q.                              \tag{4}
\]
Iterate at \(p_j=u^{j/k-1}\), from \(1/u\) to 1. With
\(\lambda=u^{1/k}\), the upper bound on \(uF(1/u)\) is
\([3^k+3\lambda(3^k-1)/2]f\le 3^{k+1}\lambda f\).
Any nonempty sampled set has entropy at least \(b_0\), and
its probability is at least \(1-e^{-1}\). This proves (3).
\(\square\)

## Transport along arbitrary walks

Now return to the **actual** padded layout with all choices already
made. No randomness of the labels or conditional independence
is assumed. Sample any walk \(V_0,\ldots,V_d\) alternating between
the two sides of the subdivided graph such that every successive
incidence is uniform in its prescribed direction. This includes
stationary nonbacktracking walks. Let \(W_j\) denote the entire
word at \(V_j\). Let \(F_j(p)\) be the mean entropy under the
**completed** marginal at that side restricted to a Bernoulli-\(p\)
subset \(S_p\) of the \(u\) positions. Thus \(F_j(1)\le\log(cM)\).
Write
\[
    D_d(p)={\mathbb E}_{S_p} H_P(W_d[S_p]\mid W_0).
\]

**Lemma 4.** For \(0<p\le q\le1\),
\[
  D_{j+1}(p)\le D_j(q)+c(p/q)F_j(q).                         \tag{5}
\]

**Proof.** Take nested \(S_p\subset S_q\) as before. Given
\(W_0\), first describe \(W_j[S_q]\). For each \(i\in S_p\)
use the completed next-symbol predictor at \(V_j\) given just
the \(S_q\) prefix. Its expected loss on the actual next
endpoint symbol is at most \(c\) times its original entropy,
by the single-bit flip and domination on the oriented incidence.
Thinning and the chain rule give (5). No conditioning on earlier
walk steps is needed in the estimate of the second cost, since
the predictor ignores that extra information. \(\square\)

For the sharper iteration use the entropy **of the entire sampled
word at a vertex given a separator**, rather than the entropy at
the endpoint given the starting word. Suppose random variables
\(C_1,\ldots,C_m\) are independent, and for walks indexed by
\(e\in[m]\) with common start \(V\), terminal words are predictable
given \(C_e\). Write \(F(p)\) for the mean actual entropy at \(V\).
By independence, for any chosen set \(S\),
\[
 \sum_e H(W_V[S]\mid C_e)\ge(m-1)H(W_V[S]).
\]
If \(C_e\) are not independent, subtract their total correlation
\(\sum_e H(C_e)-H(C_1,\ldots,C_m)\) on the right. This follows
by the chain rule, since conditional total correlation is
nonnegative.

### Paying for padding only on the selected positions

Let \(H_S\) be the real entropy of one endpoint word on a
fixed subset \(S\). For that endpoint let \(J_S\) be the sum of
conditional entropies of the *opposite* symbols at \(i\in S\)
given the earlier selected symbols of the first endpoint.
Here either direction can be used. Put
\(\delta=\sqrt{2u(\ln 2)\log c}\).

**Lemma 5.** For a Bernoulli-\(q\) subset,
\[
 {\mathbb E}J_S\le{\mathbb E}H_S+
       q E,\qquad E=b\delta+u h_2(\min\{\delta/u,1/2\}),        \tag{6}
\]
where \(h_2\) is binary entropy.

**Proof.** On the uniform real incidence, expose the ordered
symbol pairs in order. Under the completed law, given the entire
previous history, the current pair is symmetric. The sum of the
mean conditional divergences of the real transitions from the
completed ones is \(D(P\Vert Q)\le\log c\). By the binary
divergence bound and Cauchy–Schwarz, the sum of the mean total
variation distances from the completed transitions is at most
\(\delta/2\). For completeness, the divergence in nats bounds
twice the squared variation distance: group outcomes where
the first probability exceeds the second, use the log-sum
inequality, then note the second derivative of binary relative
entropy in the first probability is at least four.

For the two real symbol marginals the resulting distance costs
at most twice this amount by the triangle inequality. Passing
to any smaller prefix preserves the mean bound by convexity.
Thus there exist \(d_i\in[0,1]\) with \(\sum_i d_i\le\delta\)
bounding the mean mismatch probabilities for maximal couplings
conditional on any earlier selected prefix. Describing one symbol
given the other costs at most \(b d_i+h_2(\min\{d_i,1/2\})\)
bits on average by sending a mismatch indicator and the symbol
on mismatch. Sum over selected positions, take expectations,
and use concavity. \(\square\)

## Long-range dependence forced by any successful layout

Let \(f(p),g(p)\) be the expected *real* subword entropies
on the row and column sides, and put \(B=\log M\).
Lemma 5 gives \(g(p)\le2f(p)+pE\) and vice versa, by revealing
the row subword and then the column symbols. For a stationary
alternating walk define
\[
      D_j(p)= {\mathbb E}_{S_p}H(W_j[S_p]\mid W_0).
\]
Start on the row side. In (5) Lemma 5 now
allows replacement of \(cF_j(q)\) by \(f(q)+qE\) on row steps
or \(g(q)+qE\) on column steps.

**Theorem 6.** Take \(u\to\infty,\ b=\Theta(u^{6/5})\),
\(B=\Theta(u^2)\), \(c=O(1)\). For every successful prefix
layout, and every stationary alternating walk of length
\(2\le d\le(\log_{20}\log u)/2\) starting on the row side, some
\(p\in[1/u,1]\) satisfies
\[
  {\mathbb E}_{S_p} I(W_d[S_p];W_0)
    \ge 0.98\,{\mathbb E}_{S_p}H(W_d[S_p]).
                                                               \tag{7}
\]
The subword entropy on the right is at least
\((1-e^{-1})(b-\log 3)\). The walk distribution can be chosen
after seeing the layout. No expansion hypothesis is needed.

**Proof.** Write \(h(p)\) for the entropy function at the terminal
side. Choose \(p\) maximizing \(h(p)/p^{9/10}\) on the indicated
interval, breaking ties arbitrarily. This choice depends only on
the distribution at the terminal side. Balance gives
\[
 h(p)/p^{9/10}\ge u^{9/10}h(1/u)=\Omega(u^{21/10}),
 \qquad p\le O(u^{-1/9})
\]
since \(h(p)\le B\). For every \(q\ge p\), both sides'
entropies are at most \(2h(p)(q/p)^{9/10}+qE\). In (5)
use the real predictor bound (6) at every step. Work backward
from \(q_0=p\) with \(q_t=p\,2^{A_t}\),
\(A_0=0,\ A_t=100\cdot20^{t-1}\) for \(1\le t\le d\).
All rates are at most one eventually since \(A_d=O(\sqrt{\log u})\).
As \(D_0(q_d)=0\),
\[
 \frac{D_d(p)}{h(p)}
    \le 2\sum_{t=1}^d 2^{A_{t-1}-A_t/10}
        +\frac{2p E}{h(p)}\sum_{t=1}^d2^{A_{t-1}} .
\]
The first sum including its factor two is below \(1/100\)
since the exponents start at \(-10,-100,-2000\) and decrease
at least geometrically in magnitude. The second is \(o(1)\)
since \(E=O(u^{17/10})\), \(h(p)/p=\Omega(u^{21/10})\),
and the sum is \(u^{o(1)}\). This gives (7).
\(\square\)

### Compressing the predictor itself

The entropy comparison can be made with a **small menu of
explicit predictors**. This is needed when empirical word pairs
are sparse. For a fixed completed packet list let \(Q\) be its
law. At each step of the backwards schedule use the conditional
law under \(Q\) of the next symbol of the preceding owner given
the earlier selected coordinates of that owner. This predicts
the next owner's symbol by the flip rule. The expected real
loss bound for the entire unthinned step is
\[
             h_j(q)+qE+\log c,                               \tag{8}
\]
where \(h_j(q)\) is the actual subword entropy of the preceding
owner and in (8) we replace \(E\) by \(E'=u+(b+1)\delta\).
Use the mixture of the above predictor with the uniform
law in equal weights. Its log losses lie in \([0,b+1]\).
For predicting the owner's own symbol the total expected loss
is at most \(h_j(q)+\log c+qu\), by the chain rule for
divergence of the projected marginal and one extra bit per
selected symbol. Replacing the symbol by that of the neighbor
adds at most \(q(b+1)\delta\) by the coupling of Lemma 5.
Thus use (8) with \(E'=u+(b+1)\delta\) in place of \(E\).
This avoids any divergence bound for conditionals with different
histories.

For fixed nested subsets \(S_{q_0}\subseteq\cdots\subseteq S_{q_d}\),
the product of these predictors along the walk is a probability
kernel by successive independent generation of the next selected
symbols from the previous subword. Sum out all the intermediate
words to obtain a predictor \(K(z\mid x)\) of the terminal
subword \(z\) given the start word \(x\). Its loss on any walk
is at most that of the actual sequence of intermediate words.
Use the same nested sampling as in Theorem 6. In the sum for
the normalized loss, (8) adds at most \(d\log c/h(p)=o(1)\)
and \(E'=O(u^{17/10})\) has the same order. Hence for all
sufficiently large \(u\) the expected real loss averaged also
over the subsets is less than \(0.02h(p)\). Some fixed nested
choice with nonempty terminal set \(S\) therefore satisfies
\[
 {\mathbb E}[-\log K(W_d[S]\mid W_0)]\le 0.02 H(W_d[S]).
                                                               \tag{9}
\]
The empty set contributes zero to both sides. There are at
most \(2^{u(d+1)}\) subset choices. No rate values are needed
to describe a particular kernel.

**Theorem 7 (finite-range generators).** Assume the asymptotic
parameters of Theorem 6, \(a=2u\), and an even integer \(d\)
in its range. Suppose the original cubic bipartite graph is
simple and its subdivision has girth greater than \(2d\).
Generate row words from independent seeds attached to owners
of the subdivided graph, each row using an arbitrary function
of seeds within graph radius \(s<d/2\). Require the same
marginal row law \(\pi\) at every row. The laws and functions
may depend on the fixed graph. After sampling allow unrestricted
choice of all columns, trees and slot assignments. The probability
of any successful prefix layout is at most
\[
   2^{-\Omega(nb/2^{2d})}.                                    \tag{10}
\]
Thus this covers arbitrary nonlinear processing of incident
edge seeds, with shared columns chosen even by global search.
It is not a bound on a generator whose outputs have different
prescribed distributions at every vertex.

**Proof.** Take the stationary nonbacktracking walk of length
\(d\) from a uniform row. Its endpoints are at distance \(d\)
and have independent seeds. Both have marginal \(\pi\). For
each fixed candidate kernel and nonempty \(S\), put
\(\pi_S\) equal to the projected marginal. For a walk \(w\)
with start word \(x\), terminal subword \(z\), define
\(L_w=K(z\mid x)/\pi_S(z)\) on the support. Its expectation
is at most one by independence.

For a successful sample choose (9). The mean of \(\log L_w\)
over the uniform walk is at least \(0.98H(W_d[S])\), since
the empirical cross entropy with \(\pi_S\) dominates the
empirical entropy. The latter is at least \(b-\log 3\) by
balance. This comparison handles even sparse empirical tables.

All walks have equal weight, since the graph is biregular.
Their number \(N\) is at least \(2n\). Join two walks if the
seed balls at any of their endpoints intersect. A radius-\(2s\)
ball has at most \(3\cdot2^{2s}\) owners, and at each owner at
most \(6\cdot2^d\) walks start or end. Greedy coloring therefore
uses at most \(m=40\cdot2^{2d}\) colors. The \(L_w\)'s in a
color are mutually independent. By Hölder across colors,
\[
       {\mathbb E}\prod_w L_w^{1/m}\le1 .
\]
Thus the chance for a fixed predictor to achieve the required
mean is at most \(2^{-0.98N(b-\log 3)/m}\).
The number of kernels is at most
\[
    (J+1)2^{2b(2^u-1)J+u(d+1)},\qquad J=\lfloor cM/2^{2u}\rfloor .
\]
Use a fixed convention on null histories. The logarithm of this
menu size is \(o(nb/2^{2d})\). A union bound proves (10).
\(\square\)

### Allowing short cycles

**Corollary 8.** For degree-three bipartite graphs it suffices
that the fraction \(\epsilon\) of stationary nonbacktracking
walks with endpoints within distance \(2s\) is at most
\((b-\log 3)/(8\log M)\).
The conclusion of Theorem 7 holds with the same order of decay.

**Proof.** For a uniform walk write \(Z=W_d[S]\), and let
\(H_G,H_B\) be its entropies conditional on good and bad walks
respectively. Then \(H(Z)\le1+(1-\epsilon)H_G+\epsilon H_B\)
and \(H_B\le\log M\), since the terminal owner has at most
\(M\) choices. Use only the good walks in the likelihood ratio
argument. Their total reference loss divided by the original
number of walks is at least \((1-\epsilon)H_G\), whereas the
total prediction loss on them with the same divisor is at most
\(0.02H(Z)\) by nonnegativity. The resulting mean log ratio
is at least \(0.98H(Z)-1-\epsilon\log M\ge0.8(b-\log 3)\)
eventually. All remaining estimates go through. \(\square\)

This condition holds with high probability on a random cubic
bipartite graph formed by three independent matchings, even
conditioned on simplicity. Indeed exposing a ball of radius
\(d\) about a uniform starting row visits at most \(3\cdot2^d\)
owners. At each fresh matching query the probability of a
previously reached endpoint is \(O(2^d/n)\) by uniformity of
the remaining matching. If there is no such collision, a
nonbacktracking walk of length \(d\) ends at distance \(d\).
The expected bad fraction is \(O(4^d/n)\), so use Markov and
the [positive simplicity probability](top-annulus.md). One
can also count the bad walks directly for any given graph.

### Scope and checks

This is an obstruction for **sampling** prefix layouts. It
allows processing both ends together when constructing the
column after sampling. Tailored deterministic assignments remain
open. The next section extends the sampling obstruction even
to fragmented tiles.
The rates and block lengths in Theorem 6 are asymptotic, not
practical numerical cutoffs. Its proof needs only that the
actual pair law is dominated by a prefix-symmetric law of
constant overhead. The short predictor menu in Theorem 7
additionally uses the tree description.

Run `python -B experiments/seed_radius.py` from the research root.
The [record](../results/seed_radius.json) covers 38 real slots
in 48 completed positions, all 32 choices of side and selected
set for the smoothed comparison, 4,096 probability rows
obtained by summing out 810,000 intermediate configurations,
and 84 length-four nonbacktracking walks on the subdivided
point-line graph of the binary projective plane. The checks
use exact rational arithmetic. They check the ingredients,
not the asymptotic probability theorem. This note is outside
the Lean width proof.

## Fragmentation with a single partition per valuation

**Theorem 9.** Theorems 6 and 7 and Corollary 8 still hold for
the more general layout test of [column bridge, Corollary 4](column-bridge.md),
with arbitrary splitting of tiles. Here the partition at a
valuation must be common to all shifts of that valuation and
the group load bound can be any fixed constant times \(M/r\).
In fact the proof needs no upper bound on piece counts.

**Proof.** In each physical packet take the lower-bit trie of
its real slot addresses. At a node in level \(i<u\), let
\(m_0,m_1\) be the numbers of real descendants in the two
children, \(m=m_0+m_1>0\). When both children are occupied,
every row of one child must be in the group of **every**
column of the other, since the difference of their addresses
is \(2^i\bmod 2^{i+1}\). Thus the prefix orientation rule
holds there. At a unary node (one occupied child) erase
both symbols on all its incidences, replacing them by a
common fixed symbol, say zero. Do the same on empty subtrees.
The edited pair law \(\widetilde P\) has a completion by a
prefix tree with no increase in total slots. The edited labels
may now depend on the incidence of the owner. We use them
only to describe a predictor for the **unedited** owner words.

With a uniform real slot, let \(e_i\) be the probability of
visiting a unary node at level \(i\). If \(J_0\) is the real
packet index and \(Z\) is the entire address, the entropy
identity \(H(J_0,Z)=\log M\) yields
\[
  \sum_{i<u} e_i\le a-H(Z\mid J_0)\le\log c.                   \tag{11}
\]
Indeed unary splits have zero bit entropy. Let
\(U\) be the number of unary nodes seen on this path in
the active levels. There is even an exponential tail:
\(\mathbb E 2^U\le c\). For each nonempty packet descend
choosing a child uniformly among occupied children through
all \(a\) levels. Each real leaf has probability at least
\(2^{U-a}\), with equality if counting all levels. Sum
over leaves and packets. The finite checker verifies equality
for all 65,535 nonempty masks on 16 positions. Put
\(D_* = b\log c+u h_2(\min\{(\log c)/u,1/2\})\).
On either side a Bernoulli-\(q\) subword has expected
conditional entropy given its edited version at most \(qD_*\),
and the same in reverse, by sending the unary mask and
exception symbols. This proves that the two subword entropies
differ by at most \(qD_*\) on average. In particular
\(g(q)\le 2f(q)+q(E+3D_*)\) and conversely.

For a backwards step with \(S_p\subseteq S_q\), first use
the usual smoothed predictor (8) on the edited words. To
obtain a kernel on actual words, randomize the input by
changing each selected symbol to zero independently with
probability \(1/u\). At the output independently overwrite
each selected symbol by a uniform symbol with probability
\(1/u\). This is a normalized kernel. Its probability on
the actual pair is at least the contribution from the true
input mask, the edited transition, and the true output
mask with all erased symbols correctly guessed. For
\(u\ge2\) the added expected loss is at most
\[
     (q+p)(\log u\log c+3)+p b\log c,
\]
since \(-u\log(1-1/u)\le 2\) and (11) holds in either
direction. Hence the one-step mean loss is at most
\[
 (p/q)\big[h_j(q)+q(E'+D_*)+\log c\big]
       +(q+p)(\log u\log c+3)+pb\log c .
\]
Relative to the estimates for (9), the additional terms
are \(O(q(b+\log u+1))\) per step at bounded overhead.
Their total divided by \(h(p_0)\), with \(p_0\) the smallest
sampling rate in Theorem 6, is at most
\[
 O\left(d\,2^{A_d}(b+\log u+1)u^{-21/10}\right)=o(1).
\]
The same estimate bounds the difference in the two-sided
entropy comparison. The derivation gives the average loss
bound, hence (7), and some fixed nested predictor satisfying
(9). The kernel menu has exactly the same upper bound:
the mask randomization is part of each kernel and no actual
unary locations need be transmitted. This proves all the
assertions. \(\square\)

In particular any gain from fragmenting the unary nodes must
respect the same information restriction. A qualitatively
different relaxation is to let the owners' partition depend
on more than the valuation, for example the next few bits
of the shift; then the complete bipartite constraint used at
binary nodes no longer follows.
