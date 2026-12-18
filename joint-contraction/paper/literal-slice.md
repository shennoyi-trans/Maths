# A scalar lower bound using only genuine changes of literal signs

Take a connected simple cubic bipartite incidence graph on \(n\)
variables and \(n\) clauses. Label its three perfect matchings
\(M,A,B\), with an edge indexed by its variable on each matching.
They exist by the regular degree count in Hall's condition, applied
successively. A sign bit denotes the value at which the literal
fails. Write \(m,a,b\) for the three sign vectors. The count of
the signed formula is \(Z(m,a,b)\).

## 1. Pinning by actual signs

For the unnormalized Walsh difference in the first free matching
one has the following integer identity:
\[
 \sum_{a\in\{0,1\}^n}(-1)^{|a|} Z(m,a,b)
          =(-1)^{n+|m|}[b=m].                                   \tag{1}
\]
Indeed fix the original assignment \(x\). Each clause has one
literal from \(A\). Taking the difference for this literal gives
zero unless the other two literals fail, and then gives
\(-(-1)^{x_v}\) for the variable of the \(A\) incidence.
The matchings \(M,B\) require \(x=m=b\), proving (1).
No unspecified unary weights, unmatched ports, or arbitrary
binary probes are used. In particular the two copies of a
duplicated matching edge below always have **the same** sign.

The restriction to \(m=0\) loses no original inputs up to renaming
truth values. We keep this convention for the lower bound.
Equation (1) implies an important distinction. The entire alternating
sum on its left is trivial to evaluate. A procedure computing each
summand separately by the same linear recipe has many more constraints.

## 2. An aligned Euler tour

Use the construction in [Ternary ring, Section 3](ternary-ring.md).
Duplicate \(M\), orient both copies from clause to variable, and
orient \(A,B\) from variable to clause. Each vertex has two arrivals
and two departures. The underlying graph is connected, so following
unused edges and splicing closed walks yields a directed Euler tour.
Use site and reader bits \(X_i,Y_i\) at visit \(i\). Each reader is
matched to the other visit of that vertex by
\[
 L(x,y)=\begin{pmatrix}-1&6\\0&-2\end{pmatrix}_{x,y}.
\]
A diagonal table between \(Y_i,X_i\) implements equality. Give its
11-entry weight one at the first visit and \(1/4\) at the second
for a variable, \(-1/4\) at the second for a clause. The other
cycle link from \(Y_i\) to \(X_{i+1}\) has literal table
\(1-[z=1,x\ne s]\) in variable-bit, clause-bit order \(x,z\),
with \(s\) the failure bit. All links have the indicated orientation
along the tour, transposing this table when necessary. The identity
\(L(u,v)L(v,u)=4^u[u=v]\) gives the original count. Fractions
are units modulo every \(3^h\).

Keep the clause-side diagonal tables and the actual literal tests.
Only the \(2n\) variable-side diagonal links may be replaced.
The output of one query is an **intermediate scalar** with
these replacements. The literal tables and clause-side diagonal
tables are retained exactly, not counted as unweighted physical
paths. In particular this is a different model from the physical
exterior probes of [Joint digits, Section 3](joint-digits.md).

A query partitions the \(2n\) variable-reader links into groups.
As there, each group uses only its own ordinary internal rows \(R\)
and external targets, with each reader contributing one
\(F=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\)
factor. A direct read is allowed. The groups have disjoint internal
bits, and partition the variable targets, with arbitrary permutations.
Let \(W(y,x)\) be the product of their tables. No diagonal
variable factors are included in \(W\). Each query may have its
own wiring and partition. Allowing wirings without checking
the final cycle only enlarges the class in the lower bound.

Number the visits at each variable by their outgoing edges
\(A,B\). Write \(y=(u,v)\) and \(x=(p,q)\) for their reader
and site bits. Contracting the clause visits gives a factor
\[
  1-[p_i=q_i=m_i][u_j=a_j][v_k=b_k]                              \tag{2}
\]
at the clause with \(M,A,B\) variables \(i,j,k\).
This calculation sums the clause spin *once*. Formula (2)
retains both uses of the duplicated edge at the two site
positions. The product of matching weights at the variables
is \(\prod_i L(q_i,u_i)L(p_i,v_i)\).

Let \(Z_W\) denote this scalar. Exactly the calculation for (1)
now gives
\[
  \sum_a(-1)^{|a|}Z_W(m,a,b)
  =(-1)^n\sum_u(-1)^{|u|} W((u,b),(m,m))
                 \prod_i L(m_i,u_i)L(m_i,b_i).                 \tag{3}
\]
Crucially, the two copies of \(m_i\) occur in the same clause.
At \(m=0\), each selected bit of \(u\) contributes a factor
six including its sign, and each selected bit of \(b\) contributes
minus six. The \(2n\) baseline matching signs multiply to one.
Write
\[
 f_g(t)=\sum_{u_g}6^{|u_g|}W_g((u_g,t),0)
\]
for the function on the \(B\)-reader indices of group \(g\).
The \(A\)-reader variables summed in one group need not be
the partners of its \(B\)-readers. The pin \(p=q=0\) has
removed those dependencies. This gives
\[
     \sum_a(-1)^{|a|}Z_W(0,a,b)=(-1)^n(-6)^{|b|}\prod_g f_g(b_g).
                                                                  \tag{4}
\]
If a group has \(k\) internal rows and \(s\) readers from \(A\),
**every** entry of \(f_g\) is odd and of magnitude at most
\(10^k7^s\). Only the all-zero interior with \(u_g=0\)
contributes an odd number, namely \(5^k\). All other terms
have an even row or an explicit factor six. This is valid
for arbitrarily entangled internal wiring within the group.

## 3. Uniformity over just two matching signs is costly

**Theorem 1.** Fix the incidence graph and the directed tour.
Suppose a linear combination of \(Q\) query scalars computes
\(Z(0,a,b)\bmod 3^h\) for all signs \(a,b\), using the same
coefficients and replacements. Suppose each query uses at most
\(Cn\) internal rows and each group has at most \(r\ge1\)
variable readers. If \(h\ge\alpha n\) for fixed \(\alpha>0\), then
\[
 \log(4Q/3)\ \ge\ n\exp[-O_\alpha(r(1+C))].                       \tag{5}
\]
In particular bounded arity and linear size require exponentially
many queries. This remains true if groups containing only \(A\)
readers have unrestricted size and number, with the reader bound
retained on groups touching \(B\).

**Proof.** Denote the coefficients by \(c_j\). Taking (1) and
(4) on both sides forces
\[
  (-6)^{|b|}\left([b=0]-\sum_j c_j\prod_g f_{jg}(b_g)\right)
              =0\pmod{3^h}.                                     \tag{6}
\]
The argument of [Joint digits, Theorem 2](joint-digits.md)
applies with \(n\) free bits. For clarity, there is also a
version using just a sparse test of the signs. Put
\(K=\lceil 2Cr\rceil,\ D=10^K 7^r,\ d=\lfloor\log_3 D\rfloor\),
and \(p=\min(1/(2r),\alpha/(4(d+1)))\).
Choose each position of \(b\) independently with probability \(p\).
At a chosen position use \(c\,\mathrm{ev}_0-a'\,\mathrm{ev}_1\)
with \(a',c\) independently uniform nonzero odd integers in
\([-D,D]\). Else use evaluation at zero. With probability at
least \(3/4\) the number \(N\) chosen satisfies \((d+1)N<h\),
by Markov's inequality. On this event every tested entry of
the parenthesis of (6) vanishes modulo \(3^{h-N}\), yet the
target alone evaluates to a product with valuation at most
\(dN<h-N\).

At least \(n/(2r)\) groups meeting \(B\) have at most \(K\)
internal rows. In each of these groups fix one \(B\) index \(i\).
Choosing it alone in its group and taking \(a'=f_g(0)\),
\(c=f_g(e_i)\) kills the group exactly. The probability is
at least \(p/(2(2D+1)^2)\). These events are independent
within the query. A union bound over the queries gives
\[
 Q\ \ge\ \tfrac34\exp\left(\frac{np}{4r(2D+1)^2}\right).
\]
This proves (5). For an arity bound applying only to groups
meeting \(B\), the same argument ignores the scalar-only
groups. \(\square\)

The hypothesis on \(b\) can even be restricted to words
of weight at most \(\lfloor(h-1)/(d+1)\rfloor\), since the
successful test uses no other words. More generally, for
any \(l\) allow all weights at most \(l\) and replace \(p\)
by \(\min(p,(l+1)/(8n))\), retaining the factor \(3/4\) by
using \(\alpha/(8(d+1))\) in the first minimum. The two
exception probabilities then sum to at most \(1/4\).
This conclusion is about a restricted *input family*, with
the same precomputed rule for every allowed word.

For bounded \(r\) and \(2\le t,\ t\log(2+t)\le n\), requiring
\(\log Q=O(n/t)\) forces worst-case size \(\Omega(n\log t)\)
as \(t\to\infty\). The matching upper bound follows by
interpolating just the variable-side identity and weighted
diagonal links by [Joint digits, Theorem 4](joint-digits.md),
holding the actual clauses fixed. In particular at
\(t=(\log n)^{3/5}\) the size is \(\Theta(n\log\log n)\).
The conclusion now holds with actual duplicated literals and
no arbitrary exterior tests.

**Corollary 2 (linear advice).** Allow a decision tree to inspect
arbitrary parities of \(b\) before fixing the entire rule. On its
all-zero path let \(l\) be the rank of the questions. Then (5)
holds with \(2^l Q\) in place of \(Q\), where \(Q\) counts only
the queries at that leaf.

Indeed take a basis of the questions as the rows of \(D_0\).
The equation (6) now holds on \(\ker D_0\). Multiply the query
side by
\[
 [D_0 b=0]=2^{-l}\sum_y(-1)^{y^tD_0 b}.
\]
This preserves the target and extends (6) to every word. Two is
invertible at the working precision. Each sign splits over the
groups of its query, preserving oddness and the absolute bound.
The same random test applies. In particular sublinear advice
still requires exponentially many queries at bounded arity and
linear size. This argument does not cover arbitrary dependence
on \(a\), which would change the difference itself.

## 4. Which joint changes of signs are invisible?

For each clause \(c\) with variables \(i,j,k\) as in (2) put
\(D_c=[x_i=m_i][x_k=b_k]\), now on actual assignments. Index
the \(A\) signs by **clause** for this section. Let \(H(S)\) be
the unnormalized Walsh sum over \(a\) with character \(S\).
Its local factors before summing \(x\) are
\[
      2-D_c \quad(c\notin S),\qquad
      -(-1)^{x_j} D_c \quad(c\in S).                           \tag{7}
\]
The signs on the right are unaries at the original variable.
All remaining edges run along the cycles of \(M,B\). Multiplying
two by two matrices and taking traces evaluates any single
coefficient in polynomial time.

Form a graph on clauses by joining the two clauses incident
with variable \(i\) via \(M,B\) whenever \(m_i\ne b_i\).
It consists of paths, isolated vertices and cycles, possibly
double edges. Write \(\alpha_G\) for its independence number.

**Theorem 3.** The maximum number of independent linear checks
on the \(A\) signs for which every syndrome gives the same
sum *at every fixed assignment* is \(n-\alpha_G\). A maximizing
matrix is constructible in polynomial time.

For a check matrix \(C\) of rank \(d\), the sum of counts over
the coset \(Ca=y\) is
\[
     2^{-d}\sum_{u\in\mathbb F_2^d}(-1)^{u^ty}H(C^tu).        \tag{8}
\]
The same transform holds before summing the assignment. By (7)
a frequency survives at some assignment exactly when its support
is independent. Indeed selected clauses give consistent pins
precisely in that case, and every unselected factor is nonzero.
Thus the row space must avoid the coordinate space of a maximum
independent set except at zero, proving the upper bound.

Construct a map with \(\alpha_G\) rows whose columns on every
independent set are independent, and take its kernel as the check
space. Use disjoint row sets for different components. Pair
consecutive vertices on each path or even cycle, using a distinct
unit column per pair and one more for a leftover path vertex.
On an odd cycle of length \(2k+1\) use \(k\) such pairs and
give the leftover vertex the all-ones column on those \(k\)
rows. If selected, it occurs with at most \(k-1\) distinct
unit columns. These constructions have the asserted rank.
This proves the theorem. For example, with these checks and
\(j\) additional independent checks, only the zero frequency
of the original check space survives, but the other cosets
of that space need separate analysis. \(\square\)

## 5. After the assignment sum, more checks disappear

Assume \(n=2p\) and the conflict graph is \(p\) double edges.
Draw the directed multigraph on pairs with one arrow per \(A\)
occurrence from its variable pair to its clause pair. Its in-
and out-degrees are two. There are no loops by simplicity.

**Proposition 4.** Take the two-sign parity at every pair and
also one individual clause sign at each pair in \(K\). Every
syndrome has the same total count if and only if

* no source sends to two distinct members of \(K\), and
* the directed graph induced by \(K\) has no directed cycle.

Such a \(K\) of size at least \(p/6\) always exists. The common
total is \(12^p/2^{p+|K|}\).

Indeed (7) forces at most one selection per pair, and any such
selection in the row space must lie in \(K\). At a selected pair
the two variables are fixed to one of the two unequal words
after normalizing \(m=0\). The other clause contributes two.
At an unselected pair the four weights are \(4,2,2,4\).
The character supplied by the selected arrows out of that pair
gives sum \(12,0,4\) for zero, one or two such arrows. Hence a
selection survives exactly if no unselected source sends exactly
one selected arrow. If a source hits two distinct members of
\(K\), select just those two arrows. A directed cycle in \(K\)
also survives. Otherwise every selected arrow must originate
at a selected pair, and following predecessors forces a cycle.
This proves both directions by (8). To find \(K\), join distinct
targets sharing a source. The resulting graph has degree at
most two, so greedily keep an independent set of size at least
\(p/3\). On it the directed out-degree is at most one. Cycles
are disjoint and have length at least two. Delete one vertex
from each. The zero frequency gives the stated total.
\(\square\)

In particular the additional checks really use cancellations
between different assignments. Averaging over signings is a
different problem from evaluating one signing. The companion
[fixed-sign calculation](signed-chains.md) treats the latter.

## 6. Reproduction

Run `python -B experiments/literal_slice.py` for (1)–(4).
The [record](../results/literal_slice.json) checks all 4,608
signings of two graphs against direct clause counts, plus 216
entries of the replaced differences. For Theorem 3 and
Proposition 4 see [the companion checks](../results/signed_chains.json).
These are finite checks, separate from the width formalization.
