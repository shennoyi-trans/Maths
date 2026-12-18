# What remains after summing the exterior of a cubic SAT network?

This note continues [hidden sums](hidden-sum.md). We work at the
original point, on simple cubic bipartite incidence graphs, with
arbitrary and possibly adversarial literal signs. There are \(n\)
variables and \(n\) ternary clauses. Logarithms are binary.

**Reading guide.** The main new obstruction for an actual count
table is Theorem 20, with the four by four linear map (16) and
the matching argument of Theorem 19. It uses Lemma 1 and
Corollary 3 but can be read independently of Sections 4–8 and
the earlier special-case proofs in Section 9. Theorem 21 removes
the interaction bound for the Boolean indicator. For a scalar,
Section 8 gives the direct cycle algorithm for arbitrary signs,
and Sections 6–7 analyze the entire degree distribution for a
minority matching. Precision in the middle layers remains open
within the target time budget.

## 1. A deterministic test for exact exterior support

Call a variable a supplier if we assign it a value satisfying two
of its incident clauses simultaneously. Every variable can serve:
two of its three signs agree. Mark two such clauses, even if all
three signs agree. A probe is a clause at which we retain its
three variables. Use disjoint probe triples. Take distinct suppliers
outside the triples, marking distinct clauses away from the probes.

Delete the probe triples and suppliers on the variable side.
Delete the probes and the marked pairs on the clause side.
Test whether a matching covers every remaining clause.

**Lemma 1.** If the test passes for \(k\) probes, the joint support
after summing all other variables is exactly the Cartesian product
of the \(k\) seven-element satisfying sets. In fact there is a
common exterior assignment working on the whole product. If there
are \(s\) suppliers then every supported entry is at least
\(2^{s-2k}\).

**Proof.** Set each matched variable to satisfy its own clause, set
the suppliers as specified and choose the unmatched exterior variables
arbitrarily. Exactly \(n-3k-s-(n-k-2s)=s-2k\) are left free. A
failed probe cannot be repaired. This also proves the claim for the
empty set of probes. \(\square\)

## 2. Many simultaneous probes for every balanced cut

Use the following vertex expansion hypothesis on **both** shores,
for a constant \(0<\delta\le1\):
\[
       |N(S)|\ge (1+\delta)|S|,\qquad 1\le |S|\le n/2 .       \tag{1}
\]
Let \(D=\lceil 100/\delta\rceil\), \(B=3\cdot 2^{2D+4}\).
Use the incidence graph distance. A center means a supplier variable
or a probe clause. Require distinct centers to have distance greater
than \(2D+4\). Require the ball of radius \(2D+4\) at each center
to be a tree.

**Theorem 2.** If \(s\ge 12k/\delta\), the test of Lemma 1 passes
for every such choice.

**Proof.** Denote by \(R\) the removed variables. Take any set \(A\)
of remaining clauses and write \(X=N(A)\) in the original graph.
We need
\[
                     |X|-|A|\ge |X\cap R|.                  \tag{2}
\]

First let \(|A|\le n/2\). Split the induced graph on \(A\cup X\)
into connected components. In a component with \(a\) clauses and
\(x\) variables, \(x-a\ge\delta a\). If removed variables in
this component come from at least two centers, pick one representative
removed variable per such center. The representatives have mutual
distance greater than \(2D\). Their radius-\(D\) balls **inside
the component** are disjoint and each has at least \(D+1\)
vertices by a path to another representative. There are at most
\(4a/(D+1)\) centers since \(x\le3a\). They cost at most
\(12a/(D+1)\le\delta a\) removed variables. A lone supplier costs
just one, covered by integrality. A lone probe costs at most three,
covered when \(a\ge3/\delta\). For smaller \(a\), the entire
component lies in the probe's tree ball (at most \(4a\) vertices
and one step from the probe). It can meet only one neighbor of
the probe, since the probe itself is absent. This proves (2).

Now suppose \(|A|>n/2\). Put \(U\) equal to the complement of \(A\)
on the clause side and \(Y\) equal to the complement of \(X\)
on the variable side. All neighbors of \(Y\) are in \(U\).
We have \(|Y|\le|U|<n/2\) by regularity. In the induced graph on
\(U\cup Y\), consider a connected component with \(h\) clauses
and \(y\) variables, including isolated clauses. Then
\[
                   h-y\ge \frac{\delta}{1+\delta}h .
\]
We must pay for the **exposed suppliers** in \(X\), all of whose
marked clause pairs lie in \(U\). Charge one half to each of their
two marked clauses. If a component has charges from two or more
suppliers, representatives among their charged clauses have mutual
distance greater than \(2D\). The same disjoint-ball argument costs
at most \(2h/(D+1)\le\delta h/4\), since \(h+y\le2h\).
If it has just one charged supplier, the charge is at most one.
For \(h\ge4/\delta\) this leaves at least \(\delta h/4\).
For smaller \(h\) this component lies inside the supplier's tree
ball. It cannot meet both charged clauses because the exposed
supplier is absent. Thus its charge is at most one half, at most
half the positive integer \(h-y\). In every case at least
\(\delta h/4\) remains. Summing, and using the presence of all
marked pairs in \(U\), gives
\[
 |X|-|A|=|U|-|Y|\ge |X\cap\{\text{suppliers}\}|
                     +\delta |U|/4
 \ge |X\cap\{\text{suppliers}\}|+\delta s/2 .
\]
This covers the at most \(3k\) probe variables in \(X\), proving
(2) and hence the theorem by the matching criterion. \(\square\)

The large constants can be reduced. For example \(s\ge6k/\delta\)
already suffices in this proof. We keep the additional free bits
for the counting comparison.

**Corollary 3.** Suppose at most \(\delta n/32\) vertices have
non-tree balls of the specified radius. For all sufficiently large
\(n\), every balanced variable cut admits
\[
       k=\left\lfloor\frac{\delta n}{64 B(1+\lceil12/\delta\rceil)}
                       \right\rfloor
\]
crossing probes passing the test with \(s=k\lceil12/\delta\rceil\).
Here balanced means each side has at least \(n/3\) variables.
All choices and the matching for a given cut are computable in
polynomial time for fixed \(\delta\).

**Proof.** The smaller side with \(a\) variables meets at least
\((1+\delta)a\) clauses. At most \(a\) are entirely on that side
by degree counting. There are therefore at least \(\delta n/3\)
crossing candidates. Each greedy center deletes at most \(B\)
vertices from future consideration, by the degree-three ball bound.
Choose probes first and suppliers second. The excluded bad balls
and all previous centers together cost less than \(\delta n/16\)
at every step. \(\square\)

### Typical inputs

The hypotheses hold with probability tending to one for three
independent uniform matchings conditioned on simplicity. Here are
details including the small sets. For \(a\le n/2\),
\(b=\lfloor(1+\delta)a\rfloor\), the probability on a fixed shore
of containment in some \(b\)-set is at most
\[
 \binom nb\binom ba^3/\binom na^2.
\]
Take \(\delta=1/1024\). The ratio \(\binom nb/\binom na\)
is at most \((n/a)^{b-a}\), \(\binom na\ge(n/a)^a\),
and \(\binom ba\le(e(1+\delta)/\delta)^{\delta a}\) by
the binomial bound at \(b-a\), including zero by continuity.
Thus the summand is at most \((a/n)^{0.9a}\), since \(n/a\ge2\).
The sum tends to zero by splitting at \(\sqrt n\). For a fixed
radius, revealing a ball uses boundedly many permutation queries,
each fresh response hitting an already reached vertex with probability
\(O_D(1/n)\). Hence the expected number of bad vertices is
\(O_D(1)\). Condition on simplicity using the positive probability
bound in [top annulus, Section 9](top-annulus.md). The estimates
are asymptotic and the constants intentionally conservative.

## 3. Retaining the actual integer weights

Let \(H\) be the table on the \(3k\) probe variables whose entries
count **all** completions, split by their actual sides of the cut.
An arbitrary superset of these variables may instead be retained,
since further marginalization acts separately on each side.

**Theorem 4.** At a passing test, the minimum factorization dimension
of \(H\) is at least \(2^k\) over the rationals. Modulo \(2^P\)
it is at least
\[
       2^k\left(1-\frac{n-3k}{P}\right).                    \tag{3}
\]
For \(P=n+1\) and \(k\) as in Corollary 3 this is exponential
in \(n\). The same lower bounds apply to the table of aggregate
weights indexed just by the two failure flags of each probe
provided the bit budget in (3) is changed as described below.

**Proof.** Use one bit on each shore per probe to specify whether
the literals on that shore all fail. For the first table choose
one representative assignment per flag. Index rows by the set
\(S\) of probes where the left side fails and columns by the set
\(T\) where the right side succeeds. An entry is positive exactly
when \(S\subseteq T\), by Lemma 1. In increasing cardinality order
the square matrix is upper triangular, with positive diagonal
at most \(2^{n-3k}\). Its determinant is nonzero with two-adic
valuation at most \(2^k(n-3k)\).

In a dimension-\(r\) factorization modulo \(2^P\), lift both
factors to integer matrices. The original matrix is their product
plus \(2^P\) times an integer error. In the determinant expansion
by columns at least \(2^k-r\) error columns are needed, since
more than \(r\) product columns are dependent. Comparing valuations
proves (3). For flags aggregated over representatives, each row
and column pair sums at most \(3^k\) entries (a two-literal side
has three successes). Thus use \(n-(3-\log 3)k\) in place of
\(n-3k\). The support and triangular argument are unchanged.
\(\square\)

## 4. Eliminating the exterior before forming a table

Here is a different route to the scalar. Take **any** perfect matching
between variables and clauses and number the matched pairs \(1,\ldots,n\).
The other two matchings give permutations \(p,q\), with variable \(i\)
also occurring at clauses \(p(i),q(i)\). Normalize the matched
occurrence to be negative by complementing the variable if necessary.
In the special case where both other occurrences are positive we have
a particularly clean cancellation. Write \(S\) for a set of clauses,
identified with their matched indices, and put
\[
 W_i(S)=[p(i)\notin S][q(i)\notin S].
\]
In inclusion-exclusion, forcing all the clauses of \(S\) to fail
forces \(x_i=1\) when \(i\in S\) and \(x_i=0\) when \(W_i=0\).
Consequently the count is
\[
    Z=\sum_{S\subseteq W(S)}(-1)^{|S|}2^{|W(S)\setminus S|}.
                                                               \tag{4}
\]
Thus the low digits sum only near fixed points of the simultaneous
NOR equations \(S_i=W_i(S)\). A defect set \(D=W(S)\setminus S\)
sets \(S_i=0\) and pins both successors to zero there.
If the digraph of the remaining equations is acyclic after deleting
some \(t\) known indices, guessing those bits and using reverse
topological substitution finds all solutions for this \(D\) in
\(2^t\operatorname{poly}(n)\) time. This is only a conditional
search guarantee.

**Proposition 5.** Under two independent uniform permutations, the
expected number of sets with exactly \(d\) defects in (4) is
\[
 \sum_{s=0}^{\lfloor(n-d)/2\rfloor}
       \frac{\binom{n-s}{d}\binom{s}{n-2s-d}
                        \binom{n-s-d}{s}}{\binom ns}.           \tag{5}
\]
An out-of-range binomial is zero. The total is at most
\(\binom{\lfloor(n+d)/2\rfloor}{d}\). In particular the expected
number of exact fixed points is at most one, and the expected
number through \(h\) defects is at most \(2^{nH(h/n)}\)
for \(h\le n/2\).

**Proof.** The two inverse images of a fixed \(s\)-set are independent
uniform \(s\)-sets. Both must lie outside \(S\), and their union
has size \(n-s-d\). Choose the defects, the first inverse image
in this union, and the part of the second inverse image overlapping
the first. Equivalently choose the \(n-2s-d\) first-only elements
inside the first image. Multiply by \(\binom ns\) choices for \(S\)
and divide by \(\binom ns^2\).

For the upper bound observe that \(W(S)\) conditional on its size
is uniform, independently of the identity of the fixed \(S\).
Thus the summand in (5) is exactly
\(\binom{s+d}d\Pr\{|W([s])|=s+d\}\). Now couple all these
experiments by using the **same** two permutations on the nested
sets \([s]\). Then \(|W([s])|-s\) strictly decreases, so the
events for fixed \(d\) are disjoint. Pulling out the largest
binomial proves the bound. \(\square\)

For the simple graph model divide the expectation bound by the
probability of simplicity. This is bounded away from zero as above.
At the opposite extreme \(S=\emptyset\) is always present with
weight \(2^n\). Small support at low precision does not by itself
compute the complete integer.

## 5. A linear system for every layer

Fix \(S\subseteq W(S)\). At each position put
\[
        t_i=S_i+S_{p(i)}+S_{q(i)}-1 \in\{-1,0,1\}
\]
using integer sums (bits are indicators). Let \(D\) be the
positions of \(-1\) and \(B\) the positions of \(+1\).
These are respectively the defects and the positions whose
two successors are selected. Then with \(d=|D|,b=|B|\),
\[
       3|S|=n+b-d,\qquad
       (I+P+Q)S=\mathbf1+\mathbf1_{B\cup D}\pmod 2 .           \tag{6}
\]
Here \(P,Q\) read the successors. This gives an exact algorithm
from either end of the Hamming spectrum. In particular if
\(r=\operatorname{nullity}_{\mathbb F_2}(I+P+Q)\), then **all**
terms with \(b+d\le h\) can be summed together in
\[
       2^{O(r+h\log(2+n/h))}\operatorname{poly}(n)
\]
by choosing only the union, solving the system, and testing the
original inequalities. There is no second guess of the split.
The same bound holds for \(b+d\ge n-h\). The count
\((-1)^{|S|}2^d\) is used in full at both ends.

For independent random permutations,
\[
          {\mathbb E}\,2^r\le n+1 .
\]
Indeed for each fixed weight \(j\) and each fixed first permutation,
the image of a fixed \(j\)-set under the second permutation is
uniform, and at most one image solves the homogeneous system.
Summing over the \(\binom nj\) choices costs at most one per
weight. Thus the nullity exceeds \(t\) with probability at most
\((n+1)2^{-t}\). Nullity is directly checkable on any instance.

**The two ends can miss even parity.** In fact, the expected number
of exact fixed points with \(b\le\epsilon n\) is exponentially
small for a fixed small \(\epsilon>0\). At \(d=0\) the common
permutation coupling in Proposition 5 has
\(|W([s])|=n-2s+J_s\), where \(J_s\) is the overlap of two
uniform independent \(s\)-sets. At a hit, \(J_s=3s-n=b\).
For \(n/3\le s\le(1+\epsilon)n/3\) and \(J_s\le\epsilon n\),
discard at most \(\epsilon n\) positions of the first set. The
second set avoids all remaining positions, with probability at
most \((1-1/3+\epsilon)^s\) per choice. At
\(\epsilon=1/128\) this costs at most
\(2^{nH(\epsilon)}(2/3+\epsilon)^{n/3}<2^{-n/10}\)
per \(s\). The other end \(b\ge n-\epsilon n\) is impossible
since \(b\le s\le n/2\).

There is also an infinite deterministic example. On the cyclic
group of order \(n=5\cdot 2^j\) use \(p(i)=i+1,\ q(i)=i+4\).
This simple connected instance has exactly five fixed points,
each with \(b=n/5\). To see this use the four consecutive bits
ending at \(i+4\) to compute the preceding bit \(S_i\) by NOR
of the first and last. Encoding the first as least significant,
the transition on \(0,\ldots,15\) is
\[
       (8,0,9,1,10,2,11,3,4,4,5,5,6,6,7,7).
\]
The only directed cycle is \(2,9,4,10,5\), giving two ones in
each period. Hence the count is odd, while keeping only
\(b+d<n/5\) and \(b+d>4n/5\) gives an even result. The
matrix in (6) is invertible: over the binary field
\(X^n-1=(X^5-1)^{2^j}\) and \(1+X+X^4\) has no common root
with \(X^5-1\) (multiplication by \(X\) would give
\(1+X+X^2=0\)). This family tests the two-end truncation only.

## 6. A transfer identity and a sparse endpoint algorithm

For general signs an exact inclusion-exclusion expansion gives
a weighted transition form in which
the factor over a long chain stays two-dimensional. For a set of
failed clauses introduce bits \(S_i\). At each variable, if its
two unmatched occurrences both have the sign opposite the matched
occurrence, its local weight, including \((-1)^{S_i}\), is
\[
 T(a,b,c)=[a=0](1+[b=c=0])-[a=1][b=c=0],
 \quad (a,b,c)=(S_i,S_{p(i)},S_{q(i)}).
\]
For any sign pattern let \(u,v\) be the numbers of Boolean values
compatible with forcing the two unmatched occurrences in \(S\)
to fail, without or with the matched occurrence forced to fail.
The two weights are \(u,-v\). In particular \(u-v\) is 0 or 1:
it counts the matched occurrence being true subject to the
other two failure conditions. This exact cancellation applies
when the matched bit has no other uses. To apply it on an actual
cycle, fix the values on the third inputs and retain the second
inputs. Each factor is then a two by two transfer matrix, rows
indexed by \(a\), columns by \(b\).

When \(c=1\), its occurrence forces one value of the variable.
The restrictions on \(a,b\) now separate, and the matrix has
rank one. When \(c=0\) the matrix is
\[
       \begin{pmatrix}2&1\\-1&-e\end{pmatrix},
 \qquad e=[\text{the matched and second signs agree}],
\]
with determinant \(1-2e=\pm1\). These assertions include the
sign of the inclusion-exclusion term. Thus a fixed third input
one cuts the transfer, regardless of the other signs.

The recurrence at \(c=0\) admits an exact **integer** simplification.
Use the column basis \(v=(1,-1)^{\mathsf T}, w=(1,0)^{\mathsf T}\).
When \(e=0\), the transfer sends \(v\) to \(v\), and \(w\) to
\(v+w\). Thus a length \(l\) segment of these transfers is the
unipotent matrix \(\left(\begin{smallmatrix}1&l\\0&1\end{smallmatrix}\right)\)
in this basis. When the third occurrence also differs from the
matched one, the \(c=1\) matrix is
\(\left(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\right)\)
in the original basis, the projection onto \(w\) killing \(v\).
Consequently if all matched occurrences are unique minorities,
the two transfer matrices are simultaneously triangular. For
externally prescribed third inputs a closed cycle contributes two
when all are zero and one otherwise. This calculation by itself
forgets that \(c=S_{q(i)}\) is reused.

### Preserving the third input by an exact basis expansion

For the unique-minority matching case put
\[
 U=\begin{pmatrix}1&1\\-1&0\end{pmatrix},\quad
 U^{-1}=\begin{pmatrix}0&-1\\1&1\end{pmatrix}.
\]
Along the \(p\)-cycles insert \(UU^{-1}\) on the wires of the
clause bits, and keep the third input as a physical bit. Each
clause transmits its actual bit to a third input. If that bit
is \(z\), the equality between consecutive transfer factors gives
\[
      R_z=U^{-1}\operatorname{diag}([z=0],[z=1])U,\qquad
      R_0=\begin{pmatrix}0&0\\1&1\end{pmatrix},\quad
      R_1=\begin{pmatrix}1&0\\-1&0\end{pmatrix}.
\]
Write \(A_0=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\),
\(A_1=\left(\begin{smallmatrix}0&0\\0&1\end{smallmatrix}\right)\).
The exact answer is
\[
        \sum_z\prod_{C\text{ cycle of }p}
          \operatorname{tr}\prod_{i\in C} R_{z_i} A_{z_{q(i)}} .
                                                               \tag{7}
\]
This is useful for auditing a proposed triangularization: \(R_0\)
and \(R_1\) both break the triangular structure.

**Proposition 6 (return expansion).** Expand (7) on the third
matching using \(A_z=A_0+zE\), where
\(E=-\left(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\right)\).
For each set \(F\) of selected edges of \(q\), use \(E\) instead
of \(A_0\) at sources \(F\), and \(R_1\) instead of the identity
at destinations \(qF\). These are the only insertions. Each
source and destination is a rank-one matrix. For an untouched
cycle the trace is two. On other cycles read destinations before
sources at each site. For two successive insertions with \(l\)
intervening \(A_0\)'s the corresponding scalar is given below
(the minus sign per source is taken outside).
\[
\begin{array}{c|rr}
        &\text{source}&\text{destination}\\ \hline
 \text{source}&1&-l\\
 \text{destination}&1&1-l
\end{array}                                                     \tag{8}
\]
Indeed insert the column/row pairs
\((1,0)^{\mathsf T},(1,1)\) and
\((1,-1)^{\mathsf T},(1,0)\) for source and destination.
The entry is the previous row times \(A_0^l\) times the next
column. The sum over \(z\) uses \(\sum_z R_z=I\) at all free
positions. This proves (8), with the original bijection \(q\)
still imposed.

In particular **two adjacent destinations kill the term**:
after a destination, if the site is also a source the next
destination is reached from that source with \(l=0\), and
otherwise it is reached with \(l=1\). Hence \(qF\) is independent
on the \(p\)-cycles. A destination also forbids a source immediately
before it. These are exactly the zeros in (8), including wraparound.
Each nonzero contribution has sign \((-1)^{|F|}\) times one
minus sign per destination, so **every surviving term is positive**.
The total becomes a sum over \(F\) with the two stated restrictions,
weighted by powers of two and gap lengths. This makes the amount
lost to cancellation in (4) explicit.

### Dense end with no nullity hypothesis

**Theorem 7.** Suppose the matched occurrences are unique minorities.
Let \(k\) denote the number of selected sources in Proposition 6,
and \(h=n-2k\). No terms survive with \(h<0\). At \(h=0\)
the coefficient is either zero or \(2^{c}\), where \(c\) is the
number of orbits of the group generated by \(p,q\). At
\(0<h\le n\), all contributions of this size together can be
calculated in polynomial space with time exponent
\[
   O\left(\log n+\min\left\{
           h\log(2+n/h),\quad
           (n^{7/8}+k\log(2+n/k))/\sqrt{\log n}\right\}\right). \tag{9}
\]
For \(k=0\) use zero in the entropy term.

**Proof.** Put \(X_i=[i\in qF]\), \(Y_i=[i\in F]=X_{q(i)}\).
Nonzero terms satisfy
\[
       X_i+X_{p(i)}\le1,\qquad X_{q(i)}+X_{p(i)}\le1 .
\]
Each list has exactly \(h\) slack positions where the sum is
zero. At \(h=0\) the \(p\)-edges flip \(X\), and the \(q\)-edges
preserve it. Check by propagation, with two complementary choices
per consistent component. Sources equal destinations. Every
destination is preceded by one blank site after the last source,
so the weight is one.

For general \(h\) guess both slack sets. Each equality now gives
a flip, and each slack pins both endpoints to zero. These relations
on edges \(i,p(i)\) and \(q(i),p(i)\) have exactly the same
connected components as the original permutations together.
Every component with a slack is determined by propagation, or
inconsistent. Components without slack give the same two choices
and unit weights as above, if consistent. Reject a wrong size or
incorrect relations. Evaluate (8) once on every determined component,
and multiply. There are at most \(\binom nh^2\) guesses. The sparse
alternative in (9) follows by [loop interaction, Proposition 6](loop-interaction.md):
on each source replace \(A_0\) by \(E\) and at its destination
insert \(R_1\) in a separate position before the local matrix.
Thus simultaneous source and destination are handled in order.
The two-dimensional path products, subset codes and digit reduction
there apply unchanged. \(\square\)

**A single error set.** On a connected four-edge-connected constraint
graph the double guess improves to
\[
        \operatorname{poly}(n)\sum_{j=0}^{h}\binom{n-1}j .
                                                               \tag{10}
\]
Use the four-regular multigraph with edge lists \(i,p(i)\)
and \(q(i),p(i)\). Our task is to two-color it with precisely
\(2h\) monochrome edges, all of color zero. Given two edge-disjoint
spanning trees, at least one contains at most \(h\) monochrome
edges. Guess that tree, the exceptional edges, and one root bit.
Propagate, test and charge only to the first qualifying tree.
Four-edge-connectivity suffices by the spanning-tree packing criterion:
for every partition into \(l>1\) nonempty parts, summing the cut
bounds and halving gives at least \(2l\) crossing edges.

For completeness here is a construction. Grow two disjoint
forests \(F_1,F_2\). Start a breadth-first search from all
unused edges. From an edge \(e\notin F_i\) go to all edges of
the unique path in \(F_i\) between its endpoints, or end with
success if they are disconnected. For a shortest successful
path \(e_0,\ldots,e_t\) insert \(e_t\) in the terminal forest,
then in reverse order replace \(e_{j+1}\) by \(e_j\) in the
forest originally containing \(e_{j+1}\). During this operation
allow temporary copies between forests. Each original exchange
path remains present at its step: if an edge of it had been
removed at a later index, there would be a shortcut in the
search. Thus acyclicity is preserved and the final forests are
disjoint, with one more edge overall. Upon failure let \(R\)
be all reached edges, including the initial unused ones. Both
\(F_i\cap R\) connect every component of \(R\) by reachability
of the whole path. All edges between the \(l\) components
belong to the forests. Thus their combined size is at least
\(2(n-l)+2(l-1)\), proving completion in polynomial time.

### A common reference for the dense sum

**Theorem 8.** Suppose the constraint graph has unnormalized
Laplacian gap at least \(\lambda>0\), a fixed rational. For
arbitrary \(p,q\) satisfying this test, all the dense coefficients
with \(n-2k\le h\) together can be computed in polynomial space
and time with exponent
\[
        O_\lambda\left(
        (n^{7/8}+h\log(2+n/h))/\sqrt{\log n}\right).          \tag{11}
\]
In particular \(h=O(n/((\log n)^{1/20}\log\log n))\) reaches
the target exponent at full precision. The spectral test is
positive semidefiniteness of \(L-\lambda(I-J/n)\), with \(J\)
the all-ones matrix. A separate easy rejection uses the signless
Laplacian \(K\): if \(K-(8h/n)I\) is positive definite there
is no such coefficient with a nonzero contribution.

**Proof.** Represent the bits \(X\) as signs \(x\).
The quadratic form of \(K\) is \(\sum_{ij}(v_i+v_j)^2\)
over edges counted once, giving \(x^{\mathsf T}Kx\le8h\).
For \(h=0\) use Theorem 7. Otherwise take a vector \(v\)
with \(\|v\|^2=n\), \(v^{\mathsf T}Kv\le9h\), rejecting if
the smallest eigenvalue is greater than \(8h/n\). Only the signs
of \(v\) are needed. For exact implementation, find a negative
direction for the rational form \(K-(9h/n)I\) by symmetric
elimination, rejecting if none exists. Scaling is conceptual.
Take \(y_i=\operatorname{sign}v_i\) with zeros sent to plus.
By the reverse triangle inequality the Laplacian energy of
\(|v|\) is at most \(9h\), so its variance sum is at most
\(9h/\lambda\). Its mean lies in \([0,1]\), giving
\(\|v-y\|^2\le18h/\lambda\). Since \(K\) has operator norm
at most eight, \(y^{\mathsf T}Ky\le18h+288h/\lambda\).
Thus \(y\) violates only \(O_\lambda(h)\) edge flips.

The sign product \(x_i y_i\) changes across at most
\(O_\lambda(h)\) edges, for **every** contributing \(x\).
Using the Laplacian gap again, the smaller of the two sign
classes has size \(O_\lambda(h)\): if its size is \(a\le n/2\),
the variance sum is \(4a(1-a/n)\ge2a\). Consequently \(X\)
is within \(C_\lambda h\) positions of one of the two reference
colorings \(y,-y\). If \(C_\lambda h\ge n/2\), the ordinary
source bound suffices. Otherwise the two balls are disjoint.

For each reference apply the subset-code algorithm of (9), now
encoding the positions of the **differences** from that reference
on the \(q\) wires. The two endpoints both know the entire
reference, so recover the same bit at source and destination.
Guess per bin-pair difference counts. Count the actual source
ones within each bin and impose the desired \(k\) by a further
polynomial-range total per bin. The paths multiply the exact
matrices \(E,A_0,R_1,I\), not a truncated approximation. No
non-tree checks are missing: a forbidden term has trace product
zero by (8). The shared lengths sum to
\(O_\lambda(\sqrt n+h\log(2+n/h))\), and the overhead,
maximum degree, entry time and digit bound are as in (9).
Summing over a polynomial number of \(k\)'s proves (11).
\(\square\)

## 7. Locating the mass of the full integer

There is a direct bijection behind the cancellation. For a satisfying
assignment with true set \(T\), the true indices must all have
an incoming true predecessor under \(p\) or \(q\). On a \(p\)-cycle,
a run of ones starts at a true index whose \(p\)-predecessor is
false. These starts are precisely the destinations in \(qF\), and
their \(q\)-predecessors are forced true. Conversely specify starts
and forced true sources, taking \(F\) as these predecessors. A
cycle without starts has two constant choices if untouched, and
must be all ones if it contains a source. Between successive starts
the run can end anywhere from the last required one (the start
itself if no later source) through the site two steps before the
next start. This gives exactly the absolute value in (8) for
the gap ending in a destination, including when the start is a
source too. All other gaps contribute one. This proves the
identity directly on satisfying assignments, including all
wraparounds and coincidences allowed by simplicity.

**Theorem 9.** For *every* simple instance of Section 6 put
\(c_p=\#\mathrm{cycles}(p)\). Then
\[
                   Z\ge 2^{c_p}(5/4)^{n/5}.
\]
If the permutations generate a transitive action, the combined
weight of \(k\le a\) and \(n-2k\le a\) for any \(a=o(n)\)
is at most \(2^{c_p+o(n)}\). In particular it is an exponentially
small fraction of the integer, even with all coefficients in
both ends calculated exactly.

**Proof.** On possible destinations the forbidden pairs are edges
of \(p\) and edges between \(q(i)\) and \(p(i)\). There are no
loops by simplicity. This graph has maximum degree at most four
and a greedily found independent set of size at least \(n/5\).
Every subset of that set works. Its \(k\) starts and \(k\) sources
touch at most \(2k\) cycles, so its weight is at least
\(2^{c_p-2k}\). Sum this lower bound.

For a nonzero term with \(k>0\), the \(k\) gap factors contributing
to destinations have sum at most \(n-k\), since their available
intervals do not overlap and each start needs a preceding zero.
Their product is at most \(((n-k)/k)^k\), and also at most
\(2^{n-2k}\) by \(l\le2^{l-1}\) for integers \(l\ge1\).
There are at most \(\binom nk\) terms in a sparse layer, and
at most \(2\binom n{n-2k}^2\) in a dense layer by Theorem 7
and connectivity. The untouched cycles multiply each weight by
at most \(2^{c_p}\). These bounds give the assertion, with
the zero layer equal to \(2^{c_p}\). \(\square\)

## 8. All signs and a choice of what to transmit

For every signing fix any decomposition into the three matchings
as above. Write \(a_i\) for the failure value of variable \(i\)
at its matched clause, \(b_i\) at \(p(i)\), and \(c_i\) at \(q(i)\).
For a truth assignment \(x\), let \(D\) be the set of clauses
whose first **two** literals fail. For \(i\in D\) the third
literal must succeed. The exact count is
\[
 Z=\sum_{D\subseteq[n]}\sum_x
 \prod_i
  \left[\, [i\in D]=[x_i=a_i][x_{p^{-1}(i)}=b_{p^{-1}(i)}]\,\right]
  \left[\, q(i)\notin D\ \text{or}\ x_i\ne c_i\,\right].
                                                              \tag{12}
\]
Each inner sum is a product of traces on \(p\)-cycles. It uses
two by two matrices with entries zero or one, so it is polynomial
time and space. This is a nonnegative version of a return expansion
for **all** signs. For a chosen reference set \(D_0\) all
contributions at distance at most \(h\) obey the subset-code time
bound (11), without a spectral assumption. Mark changes on \(q\)
and reconstruct the same bit at both ends. This also holds for
the union of polynomially many disjoint balls.

**Proposition 10 (a binary constraint relaxation).**
For a *fixed* \(D\), a test by (12) is already easy. More strongly,
the family of possible *subsets* of simultaneous demands, before
requiring the other positions to be demand-free, is the independent
sets of a graph of maximum degree six: clause \(i\) prescribes
three literal values, and any conflicting pair is forbidden.
Call this graph \(J\). Every variable has three prescribed values,
thus at most two conflicts among its three pairs. In particular
\(|E(J)|\le2n\). Exact support in (12) can be smaller.

There is a useful dense edge case. Suppose the three prescriptions
at every variable are not all the same. Each variable requires at
least one omission from a compatible demand set, so \(|D|\le 2n/3\).
At equality each variable must omit just its minority clause.
Define \(D_*\) by taking the complement of the set of all minority
clauses. This is the **only** possible saturated set, and it is
tested by (12). More quantitatively, at \(j=2n-3|D|\ge0\)
there are just \(j\) extra omissions counted by incidence,
so at most \(j\) variables have a nonstandard omission pattern.
All clauses on which \(D\) and \(D_*\) differ meet a nonstandard
variable. Hence \(|D\triangle D_*|\le 3j\).
These layers therefore satisfy (11) with \(h=3j\).

**Adaptive choice for every signing.** For a general formula,
we can choose the third incidence separately at each clause and
need not require a perfect matching there if the remaining two
form a bounded-width network. There is also a uniform perfect
matching guarantee. Let \(t\) count the variables where all
prescriptions agree. This occurs exactly when the chosen third
incidence is the unique minority *sign* at that variable.
Since the three perfect matchings are disjoint, choose the one
giving the fewest such coincidences, \(t\le n/3\).
Then
\[
         |D|\le(2n+t)/3,\qquad
         |D\triangle D_*|\le 3(2n+t-3|D|).
\]
Indeed an all-equal variable has no compulsory omission and
its standard pattern includes all its clauses. Use minority
clauses only at the other variables in defining \(D_*\).

### High-density references for the actual scalar

One can sharpen this and automatically discard
geometrically impossible top layers. Let \(m_i\in\{0,1,2,3\}\)
count minority prescriptions at clause \(i\). Every feasible
demand set \(D\) obeys
\[
   \sum_{i\in D} m_i+
   \sum_{i\notin D}(3-m_i)
   \ \le\ 3(2n+t-3|D|).                                    \tag{13}
\]
To verify, charge a mismatch at a standard omission once when
the corresponding demanded clause is included and at an ordinary
position once when omitted. For a nonequal variable demanding its
minority, the other two positions are omitted, so it costs
three and uses one extra omission. For all other variables
the cost equals the number of extra omissions.

Let \(L=\#\{i:m_i=1\text{ or }2\}\) and put
\(D_0=\{i:m_i\le1\}\). The left side is exactly
\[
       L+\sum_{i\in D\triangle D_0}|3-2m_i| .
\]
Thus the reference ball can have radius
\(3(2n+t-3|D|)-L\), and negative radius rejects a layer.
There is a stronger observation giving the **same center for all
densities**. Use the actual majority prescription as the reference
value \(x_i^*\) for variable \(i\), and put \(x=x^*\oplus z\).
At a variable with conflicting prescriptions, flipping the value
loses one attainable incidence, and at an all-equal variable
it loses three. The total number of matched prescriptions is
\[
             2n+t-\sum_i w_i z_i,\quad
 w_i=1\ \text{or}\ 3 .
\]
At every clause outside \(D\) exactly one or both of the first
two prescriptions are violated. Write \(r_i\) for the number
of satisfied prescriptions there. Then
\[
        2n+t-3|D|=\sum_i w_i z_i+\sum_{i\notin D}r_i.          \tag{14}
\]
Both charges are nonnegative. Since \(D\) is determined just by
the first two occurrences, the reference
\(D_{\rm pair}=\{i:x_i^*=a_i,\ x^*_{p^{-1}(i)}=b_{p^{-1}(i)}\}\)
already gives \(|D\triangle D_{\rm pair}|\le2(2n+t-3|D|)\).

**A joint bound.** For a disagreement with \(D_0\), at least
one unit of local discrepancy above \(L\) is paid in (13).
We can also compare with the three prescriptions at \(x^*\)
one by one. The actual agreement vector differs from the
three copies of the demand bit only at the \(r_i\) positions
outside \(D\). A flipped variable changes three positions, so
the distance between the reference vector and the repeated
demand bits is at most \(3\sum z_i+\sum r_i\). This recovers
(13) and can be smaller when a lower bound on \(\sum r_i\)
is known.

### From the upper end to every density of demands

**Theorem 11.** Let \(w\) be the number of clauses satisfied by
**exactly one** literal, and let \(t_0\) be the number of variables
with three identical signs. All assignments with \(w\ge n-h\)
can be counted, separated by \(w\) if desired, in time of exponent
\[
      O((n^{7/8}+(2h+t_0)\log(2+n/(2h+t_0)))/\sqrt{\log n})
\]
and polynomial space. The bound applies in particular when the
minority signs do not form a matching. For \(t_0=0\) it holds
regardless of the density of \(D\).

**Proof.** Assign each variable initially to satisfy as few of its
occurrences as possible, with \(n-t_0\) true occurrences in all.
A flip gains one or three. Every satisfying assignment counted
above has at most \(n+2h\) true occurrences, hence differs from
this reference in at most \(2h+t_0\) variables. Communicate just
the flipped variables along the third matching. Use the same
bins as for (12), with each clause evaluating all three bits
locally after decoding and counting its exact number of successes.
The other two matching wires are internal or among the guessed
path cut bits. A position of the third matching carries a variable
bit rather than a demand bit, which makes the degree counter
possible. This proves the result. \(\square\)

For comparison, when each variable has a minority sign and we
anchor to the minority-satisfying value, let \(f\) count the
flipped variables and \(N_j\) count the clauses with exactly \(j\)
true literals. For satisfying assignments
\[
     N_2+2N_3=f,\qquad N_1=n-f+N_3 .
\]
At the other extreme each variable is anchored to its majority
and \(n-f=N_1-N_3\le N_1\). Thus the **same bit algorithm**
covers \(w\le h\) as well, now around the opposite reference.
More generally the maximum possible true incidence count is
\(2n+t_0\), so \(w\le h\) needs at most \(h+t_0\) flips there.
These calculations preserve every cross-group restriction even
if the required demand sets are dense.

### Obstruction to reference balls, even with adaptive matchings

**Theorem 12.** On any simple cubic graph with no four-cycle, give
all literals positive signs. For every decomposition into three
perfect matchings, the family of feasible demand sets in (12)
contains a Boolean cube of dimension at least \(n/32\) (all subsets
of a fixed set). Moreover there is one probability law on satisfying
assignments, independent of the decomposition, such that any one
ball of radius \(o(n)\) in demand space has probability
\(2^{-\Omega(n)}\), uniformly over the decomposition and center.
Thus even choosing a matching and a reference adaptively from a
list of \(2^{o(n)}\) pairs leaves assignments uncovered.

**Proof.** Greedily choose clauses at mutual incidence distance
greater than four. There are at least \(n/(1+6+24)=n/31\)
such clauses. From each chosen clause, independently select
one of its three variables uniformly to be true and set the
other two false. All remaining variables are true. Every other
clause meets at most one assigned variable, by absence of
four-cycles and by separation. Hence the assignment satisfies
the formula and no other clause demands a third literal.
For every fixed matching the demand bits on the chosen clauses
are independent Bernoulli \(1/3\). This proves both support and
the uniform ball bound, since each pattern has probability at
most \((2/3)^{n/31}\) and each ball has \(2^{o(n)}\) patterns.
Use the union bound for a list. \(\square\)

The same argument permits a mix of short variable and demand
descriptions: on these assignments a specific full variable word
has probability \(3^{-m}\), where \(m\) clauses were chosen.
In particular arbitrary centers in either representation, including
the centers above, cannot cover the whole input by subexponentially
many small balls. This is a support obstruction, not a bound on
the cost of summing a large set of words at once.

**Corollary 13 (arbitrary signs).** Every passing certificate with
\(k=\Omega(n)\) in Lemma 1 excludes such a cover, for the very
same signing. In particular this holds simultaneously for all
signings with high probability in the model of Corollary 3.
Use the common exterior assignment. Independently choose the
unique successful literal of each probe uniformly. For any fixed
rule designating one incidence per clause as third, even without
the matching condition, the projected demand bits on the probes
are iid Bernoulli \(1/3\). The preceding probability proof needs
only these projected bits. It even permits arbitrary lists of
subexponentially many individual demand strings. With \(s\)
suppliers, at least
\[
       (1-2^{-\Omega(n)})3^k2^{s-2k}
\]
distinct assignments escape the list of small balls, since the
unused exterior bits in the proof of Lemma 1 can be varied too.

**Theorem 14 (relative mass for monotone inputs).** Under the
hypotheses of Theorem 12, the fraction of **all** satisfying
assignments captured by any \(2^{o(n)}\) such balls is at most
\(2^{-\Omega(n)}\). The same holds for a mix of demand and
variable balls. The choices of third positions need not be
matchings.

**Proof.** Choose the probes at distance greater than eight instead
of four. This gives at least \(n/(1+6+24+96+384)=n/511\).
Around each probe take the variables in its three positions and
all variables sharing any clause with those three. This region
has size at most \(3+3\cdot2\cdot2=15\). The regions are
disjoint by distance. For any exterior fixing with a completion,
make all region variables outside the triple true. Set the triple
to all true, or set just the designated third literal true.
Each gives a valid completion inside the region: every other clause
meeting the triple has another region variable true by the
no-four-cycle assumption, and all other touched variables could
only have increased. Under the uniform solution measure each
value of the probe demand thus has conditional probability at
least \(2^{-15}\). The same holds for either value of a designated
variable on the probe, using a different singleton when needed.
This remains valid given earlier probe outcomes by averaging over
the exterior of the current region. Any prescribed pattern on
the probes therefore has probability at most
\((1-2^{-15})^{n/511}\). Summing over the balls proves the result.
\(\square\)

In particular even a subexponential list of encodings, each with
sublinear bit budget for specifying the complete demand string,
captures only an exponentially small fraction on these inputs.
The proof does not require Hamming balls if the decoded lists
have size \(2^{o(n)}\). It does require that each code specify a
single string. For further progress a term may have to combine
many strings algebraically, or depend on the actual external
weights without reconstructing the demand bits.

### Exact polynomial-space recombination with a budget for exceptions

One can make the conclusion quantitative for algorithms testing only
part of the demand word. Suppose a code fixes the demand on a set
\(A\) of at least \(\alpha n\) clauses, leaving everything else
unrestricted, where \(\alpha>0\) is constant. Both the set and the
rule for the third positions can depend on the code. Greedily select
the probes of Theorem 14 **within that set**, yielding at least
\(|A|/511\) probes. The same proof bounds the captured mass of a
single code by \((1-2^{-15})^{|A|/511}\). Hence even partial
reconstruction of any constant fraction of the word on each branch
requires exponentially many branches for positive enumeration.

In the opposite direction (12) works with **either orientation
on each return separately**. Along a third matching choose some
positions to transmit their demanded-status bit, and the rest to
transmit the truth of the third literal. In the latter case attach
the indicator of the transmitted truth at the variable and evaluate
the entire ternary clause at the receiving end. All remaining factors
are on the same two-state cycles. For every assignment there is
exactly one consistent code. A ball about any given hybrid reference
is thus computable at (11), without a gap assumption. In the
monotone case a fixed truth bit has the same two conditional
alternatives on a probe as a demand bit, by the proof of Theorem
14. This proves the partial-reconstruction obstruction for hybrid
references as well.

## 9. A signed obstruction for products of local binary factors

**Theorem 15.** Suppose a passing certificate has \(k\) probes and
no other clause contains two variables of their union. Consider
the full SAT indicator on assignments, over a field or modulo
\(2^P\), \(P\ge1\). Write it as a sum of \(s\) products of
arbitrarily signed factors. In each product, permit arbitrary
unaries and at each original clause a factor on any two of its
variables (also constants and one-variable factors). Different
products may keep different pairs. Then
\[
                          s\ge (6/5)^k .                      \tag{15}
\]
The bound holds for the probes of Corollary 3. In the monotone
case it also holds with \(k\ge n/31\) on any simple cubic instance
without four-cycles, by fixing the exterior of Theorem 12 to one.

**Proof.** Use the common exterior assignment of Lemma 1. Keep
all three bits of each probe. The resulting function is precisely
the tensor product of the \(k\) clauses. In each product, after
restriction all factors are local to a single probe or constant,
and each probe contributes a binary factor times a unary on the
remaining position. For a quotient ring reduce the identity
modulo two. Choose independently one of the three variables of
each probe for the row side, leaving the other two for columns.
The target matrix has rank \(2^k\) for every choice, since each
clause matrix has an invertible two by two minor.

For any one product its rank is at most the product of local
bounds, equal to one if the isolated bit is on the row side,
and at most two otherwise. The expected rank is at most
\((5/3)^k\), regardless of signs or the chosen pairs. Average
rank subadditivity to get (15). The probe tree balls and separation
in Corollary 3 ensure the extra clause condition. \(\square\)

More generally if each product keeps up to \(j\) ternary factors
on the probes, the same argument gives \(s\ge(6/5)^{k-j}\).
Thus canceling positive and negative summands, choosing a different
perfect matching for each summand, or using arbitrary two by two
local factors does not suffice in this pointwise model. The
proof applies to a decomposition preserving the answer for all
unary probes by taking those probes to fix the input assignment.
Its hypothesis matters for scalar evaluation: the common exterior
assignment need not be respected by an identity for just the total.

### Arbitrary rewiring, including paths and cycles chosen per term

**Theorem 16.** Fix \(d\) and \(\epsilon>0\). In the random simple
cubic model of Corollary 3, with probability tending to one,
simultaneously for all signings, every pointwise decomposition
into products of unaries and arbitrary binary factors on the
original variables needs \(2^{\Omega_{d,\epsilon}(n)}\) terms
if in each term the simple graph of binary pairs has maximum
degree at most \(d\) and at most \((3-\epsilon)n\) edges.
The graph, factors and signs can all change from term to term.
The result also holds on **every** monotone instance without
four-cycles, with no expansion assumption. In particular this
covers arbitrary unions of paths and cycles on the assignment
bits, even when the edges do not follow original clauses.

**Proof.** It suffices to have a deterministic set of at least
\((1-\epsilon/6)n\) eligible clauses whose three variable pairs
are all distinct over the set, and a constant radius \(R\) such
that every subset at mutual incidence distance greater than \(R\)
admits a common exterior fixing. Take \(0<\epsilon\le3\).
For the monotone case take all clauses and \(R=4\). For the
random case restrict to tree-ball clauses in Theorem 2: their
fraction is \(1-o(1)\) with high probability. Increase the
constant \(R\ge2D+4\) enough that disjoint radius
\(\lfloor R/2\rfloor\) balls imply at most
\(\lfloor\delta n/(64B(1+\lceil12/\delta\rceil))\rfloor\)
chosen clauses. This is possible since the graph is connected
by (1) and each ball has at least
\(\min(n,\lfloor R/2\rfloor+1)\) vertices. Suppliers can
then be chosen greedily as in Corollary 3.

Independently mark each eligible clause with probability \(1/2\),
choosing independently a uniform pair of its three variables.
Keep marked clauses with no other mark within distance \(R\).
Use a common exterior fixing, and on each kept clause fix its
third literal to fail. Put one chosen variable in the rows and
the other in the columns, with any predetermined orientation.
For \(K\) kept clauses the target rank is \(2^K\). Always
divide the rank of **each** term by the same \(2^K\) before
taking expectations, since \(K\) is random.

Fix one term. At least \(\epsilon n/2\) eligible pairs are
missing, hence at least \(\epsilon n/6\) eligible clauses have
a missing pair. On eligible clauses form an auxiliary simple
graph joining two if their distance is at most \(R\), or if
a binary factor of this term connects their variables. Its
maximum degree is at most \(A=3\cdot 2^R+9d\): each of three
variables has at most \(d\) neighbors, each in three clauses.
From the clauses with a missing pair greedily select at least
\(\epsilon n/(6(1+A^2))\) at mutual auxiliary distance greater
than two. For each, specify one missing pair. With probability
at least \(\theta=2^{-1-A}/3\) the clause is marked, this
pair chosen, and all its auxiliary neighbors unmarked. These
events are independent because their closed neighborhoods
are disjoint.

Each such success isolates both retained variables of the pair
in the restricted term. Every incident factor became unary or
constant, so the normalized rank is at most \(2^{-J}\) for
\(J\) successes. Its expectation is bounded by
\[
           (1-\theta/2)^{\epsilon n/(6(1+A^2))}.
\]
Rank subadditivity and linearity of expectation prove the
claim. As before the argument works over every field and by
reduction modulo two at every positive binary precision. No
union bound over possible term graphs is needed. \(\square\)

The term model does not include unboundedly many hidden summation
variables. An additional hidden bit per clause can implement
inclusion-exclusion with binary interactions. Up to \(o(n)\)
hidden Boolean variables per term can be allowed by expansion,
provided the visible pair graphs obey the same bounds.

### Removing the maximum-degree restriction

**Corollary 17.** In Theorem 16 one can drop the maximum-degree
assumption altogether, keeping the edge count. More generally an
arbitrary term with \(O(n)\) distinct pairs missing at least
\(\epsilon n\) of the original clause pairs obeys the same
exponential estimate, with constants depending on the edge bound.

**Proof.** Write \(Cn\) for the term's edge bound. Start from
the \(\epsilon n/6\) clauses with a missing pair in the proof,
retaining at least \(\epsilon n/12\) clauses whose three variables
all have term degree at most \(d_0=\lceil72C/\epsilon\rceil\).
Indeed at most \(2Cn/d_0\) variables have larger degree, each
in three clauses. Use the same mark experiment. Each retained
clause has the same isolating event, with probability at least
\(\theta_0=2^{-1-3\cdot2^R-9d_0}/3\).

For concentration, remove the term edges incident with any
variable of degree above \(D_0\gg d_0\). There are at most
\(2Cn/D_0\) such variables. In the remaining graph use the
same isolation test at the retained clauses. Each success has
probability at least \(\theta_0\) and the dependency graph of
these events has degree at most
\(A_0^2\), \(A_0=3\cdot2^R+9D_0\), by the distance-two
argument. Consequently the number \(J\) of successes falls
below \(\epsilon n\theta_0/24\) with exponentially small
probability for fixed \(D_0\). To see this, greedily color
the dependency graph with \(m=A_0^2+1\) colors. By Hölder
and independence within each color,
\[
   {\mathbb E}\,2^{-J/m}
      \le \prod_i (1-\Pr(E_i)/2)^{1/m}
      \le \exp(-\epsilon n\theta_0/(24m)).
\]
Markov's inequality gives the claimed exponential tail since
\(\ln 2<1\).

In the true graph fix the visible high-degree bits in all possible
ways, preserving their indicators locally. Each fixed term has
normalized rank at most \(2^{-J}\), since no selected good
pair involves such a bit. Thus the original normalized rank is
at most \(\min(1,2^{2Cn/D_0-J})\). Taking
\(D_0>96C/(\epsilon\theta_0)\) gives the conclusion. The
restriction distribution was common to all terms. \(\square\)

### A linear determinant test removes the missing-pair hypothesis

For a single triple a product of three arbitrary pair factors
has a constraint not visible to flattening rank: the product
of its four even-parity entries equals the product of its four
odd-parity entries. Each factor value occurs once on each side.
A signed clause violates this equation. Directly expanding it on
a sum would produce mixed terms. Instead use the following **linear**
map on the eight entries, where \(e_i,o_i\) are arbitrary enumerations
of the even and odd entries:
\[
 \mathcal D(T)=
 \begin{pmatrix}
 e_1&o_1&0&0\\
 0&e_2&o_2&0\\
 0&0&e_3&o_3\\
 o_4&0&0&e_4
 \end{pmatrix}.                                              \tag{16}
\]
Its determinant is the difference of the two products (only the
identity and the four-cycle contribute). Its rank is four on a
signed clause, at most three on every product of binary factors.
This holds over *every* field.

**Theorem 18.** Under the graph and signing hypotheses of Theorem
16, for each fixed \(C\), **every** pointwise decomposition into
products of at most \(Cn\) arbitrary binary interactions plus
arbitrary unaries needs \(2^{\Omega_C(n)}\) terms. This includes
products containing all three pairs of every clause, arbitrary
rewirings and unbounded maximum degree. It holds over every
field and at every positive binary precision. More generally a
term can include higher-arity factors provided the graph connecting
every pair appearing in a common factor has at most \(Cn\) edges
and no one factor sees all three positions of any eligible clause.

**Proof.** Choose at least \(n/2\) eligible clauses as in Theorem
16. Mark them independently as before and thin at radius \(R\).
Fix the common exterior but now retain **all three** bits of
each kept clause, and apply the tensor product of the maps
(16), one per kept triple. This is a single linear map, even
on inputs that do not factor over triples. Normalize rank by
\(4^K\). The target has normalized rank one. For each term
use the truncation, neighbor events and coloring of Corollary
17, now with no missing-pair requirement and no random pair
choice. More explicitly take \(d_0=\lceil24(C+1)\rceil\),
so at least \(n/4\) eligible clauses have all degrees at most
\(d_0\). For the graph truncated at \(D_0>d_0\), each has
isolation probability at least
\(\theta=2^{-1-3\cdot2^R-9d_0}\). Except with exponentially
small probability \(J\ge n\theta/8\) isolated triples survive.

Fixing the high-degree bits separates those triples completely
from all other kept triples. The function on each isolated
triple is a product of factors depending on at most two of its
bits. Its image has rank at most three even when all three
possible pairs occur. The remaining image has dimension at most
\(4^{K-J}\) on either side. Rank subadditivity over the high
bits gives the normalized bound
\[
                \min(1,2^{2Cn/D_0}(3/4)^J).
\]
Take \(D_0>32(C+1)/(\theta\log(4/3))\). The expectation
is exponentially small uniformly in each term. Averaging the
linear-map rank bound on the sum proves the claim. The earlier
argument allowing \(o(n)\) hidden bits still applies after
expansion under the same visible hypotheses. \(\square\)

### One common fixing and an explicit bound

There is a simpler, stronger quantitative argument. It also gives
a bound for \(C\) growing with \(n\). Fix **one** list of \(k\)
probes with a common exterior and no other clause meeting two
retained positions, as in Theorem 15. Consider a sum of products
over its \(k\) triples after this exterior fixing. Each term can
have all within-triple pair factors. Count only the number \(m\)
of edges of its *interaction graph on triples*: two triples are
adjacent if some factor sees both. Allow a factor on arbitrarily
many triples, seeing at most two bits in each. No degree bound
or common graph is required.

**Theorem 19.** For \(k\ge1\), when every term has at most \(m\)
such edges the number of terms satisfies
\[
                   s\ge \exp\!\left(\frac{k^2}{256(k+m)}\right).
                                                               \tag{17}
\]
In particular one gets an explicit exponential bound even for
the \(k\) independently signed clauses themselves. Every original
interaction graph on variables with at most \(Cn\) edges gives
\(m\le Cn\), so this subsumes Theorem 18.

**Proof.** Choose a random subset \(U\) of the fixed probes,
retaining each independently with probability \(p\). Fix unchosen
probes to arbitrary satisfying assignments. Apply (16) to the
retained triples and normalize by \(4^{|U|}\). If the induced
interaction graph has \(J\) isolated vertices, normalized rank
is at most \((3/4)^J\). Estimating this last expectation by the
mean degree alone would be incorrect for a star. Instead use
the size of a **matching**: fix every bit on the endpoints of
any maximal matching of size \(l\) in the induced graph. This
leaves no edges and costs at most \(8^{2l}\) assignments. The
fixed triples have only one nonzero entry each, hence image rank
one. All other local ranks are at most three. Normalized rank
is at most
\[
          (3/4)^{|U|}(8/3)^{2l}.
\]
Expand \((64/9)^l=(1+55/9)^l\) into a sum over all submatchings
of the chosen matching, then enlarge it to all matchings in the
induced graph. For a fixed matching of size \(j\) its endpoints
are distinct, so
\[
 \mathbb E[\text{normalized rank}]
 \le (1-p/4)^k
       \sum_{j\ge0}\binom mj
        \left(\frac{55}{9}\left(\frac{3p/4}{1-p/4}\right)^2\right)^j
 \le \exp(-pk/4+4mp^2)
\]
for \(p\le1/8\), since \(55/(16(1-p/4)^2)<4\).
Choosing \(p=k/(32(k+m))\) gives an exponent at most
\(-k^2/(256(k+m))\). The target has normalized rank one
for every restriction, proving (17). \(\square\)

## 10. The same obstruction **after** the exterior sum

**Theorem 20.** Consider **any** nonnegative integer table \(H\)
on \(k\) triples, supported exactly on the Cartesian product of
the seven satisfying words of \(k\) signed clauses. Assume every
positive entry is at most \(2^a\). The entries may otherwise be
arbitrarily correlated. For decompositions of \(H\) in the model
of Theorem 19 the required term count over the rationals is at
least (17). Over \(\mathbb Z/2^P\), \(P>a\), the bound is
\[
      s\ \ge\ (1-a/P)\exp\!\left(\frac{k^2}{256(k+m)}\right).
                                                               \tag{18}
\]
In particular take the full marginal of Lemma 1, \(a=n-3k\),
\(P=n+1\). This gives an exponential bound on the **actual**
weighted marginal for \(k=\Omega(n)\), \(m=O(n)\).

**Proof.** Use the restrictions of Theorem 19, fixing each omitted
triple to any satisfying word. In one copy of (16) deleting the
unique forbidden entry leaves a bipartite path on eight vertices:
the original pattern was an eight-cycle. Each path has a unique
perfect matching, and can be permuted into upper triangular form
with all four diagonal positions present, by peeling degree-one
rows or columns. Use the corresponding row and column permutations
in each copy separately.

The tensor product of the **linear maps** has the following
entry formula, even on \(H\) that is not a tensor product. Each
matrix position receives zero if any of its local positions is
outside the pattern. Otherwise it receives the value of \(H\)
at the unique tuple of local words labelling those positions.
This follows on the coordinate basis and hence by linearity.
Thus the target matrix is upper triangular in lexicographic order,
and every diagonal entry lies in \([1,2^a]\) by exact support.
The rational rank normalized by \(4^{|U|}\) is one. Its determinant
valuation is at most \(a4^{|U|}\), so the lift argument of
Theorem 4 gives normalized intermediate dimension at least
\(1-a/P\).

For clarity, do **not** reduce the marginal modulo two in this
argument. Instead lift each local factor of each term separately
to the integers before restricting and applying (16). Every
product has precisely the same structural rank upper bound over
the rationals as in Theorem 19. The sum of these integer images
agrees with the target modulo \(2^P\). Its rational rank is
at least \((1-a/P)4^{|U|}\) by the same determinant argument,
so subadditivity and the identical averaging proof give (18).
\(\square\)

**A sharper precision observation.** In this application even the
constant factor \(1-a/P\) can be improved by the number of
solutions: the \(4^{|U|}\) diagonal entries count disjoint sets
of assignments, so their geometric mean is at most
\(Z/4^{|U|}\). One may use the smaller of \(a\) and
\(\log Z-2|U|\) before averaging. At \(P=n+1\), already
\(a=n-3k\) suffices.

**Scope.** A pointwise sum of sparse products on the retained
variables, or equivalently a single representation correct for
every subsequent unary pinning of those variables, faces this
obstruction. Theorems 19 and 20 allow any coefficients, including
signs, over the indicated rings. They do not apply to a scalar
identity that deliberately loses the values at individual pinnings.
Nor do they exclude terms that keep genuine three-way factors,
or large auxiliary summations shared across probes. These are
exactly the distinctions needed when proposing a new joint sum.

### Bit accounting and dense binary interactions

For an expansion with \(b\) shared Boolean indices, \(s\) outer
summands and residual factors as in Theorem 20, expansion of the
indices gives
\[
 b+\log s\ \ge\
 \frac{k^2}{256(k+m)\ln 2}+\log(1-a/P).                      \tag{19}
\]
Thus at \(k=\Theta(n)\), \(m=O(n)\), \(P=n+1\) a sublinear
budget for both terms is impossible. Even ignoring constants,
achieving \(b+\log s=O(n/(\log n)^{11/20})\) requires
\(m=\Omega(n(\log n)^{11/20})\) in that model. This is an
interface size comparison. A solver can sometimes sum exponentially
many index assignments faster than their number.

**Theorem 21 (no edge bound for the indicator).** For \(k\)
disjoint signed clauses, a pointwise representation of their
product modulo \(2^P\), \(P\ge1\), as a signed sum of products
of arbitrary unary and binary factors on the visible bits
requires \(\exp(\Omega(k))\) summands even with *all* pairs
available in every summand. The common exterior fixing transfers
this to the full indicator in Theorem 16. More generally it
applies whenever the target support modulo two is exactly the
product of the satisfying sets.

**Proof.** Reduce the identity modulo two. In each summand discard
all-one factors and ignore a summand with a zero factor. In the
interaction graph on triples every remaining inter-triple edge
has a factor that vanishes on some pair of bits. Keep every
triple independently with probability \(1/2\); for each discarded
triple independently choose a uniform satisfying word. As before
apply (16) on the kept triples and normalize by \(4^{|U|}\).
For a term take a maximal matching on its **original** graph,
of size \(l\). If \(l\ge k/64\), each matching edge independently
has probability at least \((1/2)^2(3/7)^2=9/196\) of being
fixed at a zero of its factor. The expected normalized rank
is therefore at most \((1-9/196)^{k/64}\).

If \(l<k/64\), the \(2l\) endpoints cover all edges. Expand the
kept endpoints as in Theorem 19. The expected normalized rank
is at most
\[
      (8/3)^{2l}(7/8)^k\le ((8/3)^{1/32}7/8)^k .
\]
Both bounds decay exponentially, independently of the graph.
The target always has normalized rank one. Average
subadditivity as before. \(\square\)

The parity condition is important in this last extension. Theorem
20 needs no such condition on the nonzero exterior weights.

## Verification and status

Run `python -B experiments/exterior_completion.py`. The script
checks the following against independent enumerations.

* Fifteen passing exterior tests on 9 to 18 variables, including
  full support and both versions of the integer marginal with
  finite-precision pivot valuations. Unsuccessful searches for
  a packing are not used as lower-bound evidence.
* All 15,017 ordered pairs of permutations through size five for
  (5), allowing coincidences. For the 611 simple wiring tests
  compare (4), (6), the return matrices, the gap weights and
  direct counting, including the count per exact set of starts.
  The deterministic middle examples include \(n=5,10\).
* All 512 signings on the three by three complete bipartite graph
  and 21 larger signed examples for the cycle formula, (13),
  (14) and the two bounds on flips in Theorem 11. All 2,187
  third-position rules on the Fano incidence graph were tested on
  all 64 monotone solutions.
* The eight clause determinants, 4,096 binary and 1,000 signed
  three-pair products, and the averaged maximal-matching estimate
  on all 1,099 labelled simple graphs on one through five vertices.

These are mathematical arguments and finite checks, outside the Lean
library. The source running-time estimates in (9), (11) and their
uses follow the existing contraction proof. The experiments do not
implement the asymptotic source solver. The two-end algorithms leave
the middle contribution open. Proposition 5 estimates an expectation
for a restricted sign model, not the work to locate its fixed points.
