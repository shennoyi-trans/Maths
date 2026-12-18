# Can regrouping expose a common boundary operator?

We use the edge and vertex equations (1) of [sliding channels](sliding-channels.md).
Each physical vertex is a cubic variable equality or a signed ternary
clause. Contract all wires internal to each group and use one port
for all wires going to the same neighbouring group. The groups need
not be internally connected. No physical wire is discarded.
The local tests and the simultaneous obstruction hold over arbitrary
fields, including characteristic two. Section 6 treats finite precision.

## 1. Local tests on trees

For a nonzero table \(A\), denote by \(D_i(A)\) the image of
\(X\mapsto X^{[i]} A\) on port \(i\). The common output space is
\(D(A)=\bigcap_i D_i(A)\). It always contains the scalar line.
This tests the action on the table, avoiding spurious null directions
on unused port coordinates.

**Lemma 1.** If \(A=\bigotimes_j A_j\), with each port bundling
all its factors, then \(D(A)=\bigotimes_j D(A_j)\). A missing
port of \(A_j\) is a one-dimensional port and forces its common
output space down to the scalar line.

**Proof.** Endomorphisms on a product port are spanned by tensor
products. Thus \(D_i(A)=\bigotimes_j D_i(A_j)\). To intersect,
expand an element in bases of all factors except \(j\). Each
coefficient in the remaining factor must belong to every
\(D_i(A_j)\). Intersect these requirements over \(j\), choosing
bases extending the common spaces. The reverse inclusion follows
by tensoring. \(\square\)

**Lemma 2.** Suppose a tree component has two ports each using
just one wire of that component, at different physical vertices.
Its common space is the scalar line for every choice of signs.

**Proof.** For the two wires, the required relation after closing
the other wires by arbitrary product functionals is \(XM=MY^t\)
for every resulting two by two matrix \(M\). Use the unique path.
Every branch off it can supply an arbitrary vector, by the
induction of [hidden sums, Proposition 6](hidden-sum.md).
In particular one can make all path matrices invertible. Keeping
all but one matrix fixed and varying that matrix transports the
relation to its two adjacent legs. Explicitly, write \(M=PLQ\)
with \(P,Q\) invertible and \(L\) at the varying site. Then
\(P^{-1}XP\,L=L\,QY^tQ^{-1}\).

At each site the possible \(L\)'s span the two individual rank-one
terms of the vertex in its local equality bases. These are the
coordinate vectors for a variable, and the all-ones and failure
vectors for a clause. Thus the two transported operators are
diagonal in the respective bases (dual bases on the right when
writing right multiplication), with the same two eigenvalues
assigned to matching terms. At two consecutive sites the operators
on their shared wire are transposes: using fixed invertible local
matrices \(L_0,L_1\), the left transport at the second site is
\(L_0^{-1}(P^{-1}XP)L_0\), exactly the right transport at the
first. A diagonal matrix with the all-ones vector as an eigenvector
is scalar. The two sites are of opposite types, so this forces
\(X,Y\) scalar, proving the claim. \(\square\)

## 2. Counting partitions chosen after seeing the wiring

Use \(N=2n\) physical vertices, with three independent uniform
matchings between the two shores, conditioned on simplicity.
For a partition into \(k\) groups let \(d_i\) be the number of
distinct other groups seen by group \(i\), \(m=\sum d_i/2\)
the edge count of the simple quotient, \(r=N-k\), and
\[
           L=3N/2-m,\qquad C=L-r=N/2+k-m .
\]
Here \(L\) counts internal wires and the excess multiplicities
between groups. Note that \(L\le 6r\) since each lost wire touches
a nonsingleton group and these groups have at most \(2r\) vertices.

**Theorem 3.** With probability tending to one, simultaneously
for all partitions with largest group size \(s\),
\[
          C\log_2 N\ \le\ 3N\log_2 s+12N .
          \tag{1}
\]
Consequently, for \(s=N^{o(1)}\), \(C\le o(N)\) uniformly.
For a quotient of maximum degree three, \(C\ge r/2\), forcing
all but \(o(N)\) vertices to be singleton groups.

**Proof.** Name each group by its smallest vertex. There are
at most \(2^N N^r\) choices of the representatives and the
other memberships. For each, choose \(m\) physical rows (of the
\(3N/2\) matching rows, directed from left to right) as the
first witnesses of the distinct quotient edges. Store the physical
destination in at most \(N^m\) ways. For every remaining row,
its destination is in the source group or a neighbour now revealed,
at most \(s(1+3s)\le4s^2\) choices. This overcounts freely but
specifies the complete matching triple. Divide by
\((n!)^3\ge (N/(2e))^{3N/2}\). For fixed \(r,m,s\), the probability
before conditioning is at most
\[
    N^{-C}\,2^{(1+3/2+3+(3/2)\log_2(2e))N}\,s^{3N}.
\]
The constant in parentheses is less than ten. Union over the
polynomially many triples and condition on simplicity, which has
probability bounded away from zero as in
[exterior completion, Section 2](exterior-completion.md).
\(\square\)

## 3. Unbounded quotient degree and arbitrary defects

For a group of size \(a\), with \(d\) distinct neighbours, call it
rigid if its common output space has dimension at most one.
Count a zero table as rigid. The following estimate also applies
to groups containing many internally disconnected pieces.

**Lemma 4.** Over any field a nonrigid group with \(a\ge2\)
in a *simple* physical graph satisfies
\[
                 d\le a+2-a/128 .
\]
**Proof.** Choose a component with a nonscalar common output
using Lemma 1. It sees all \(d\) neighbours. Let its size be
\(h\le a\). It has \(w=h+2-2g\) exposed wires, where \(g\)
is the number of independent cycles. Put \(l=w-d\), so at most
\(2l\) wires are in nonsingle ports of the component. We need
to bound the number of singleton wires given that any two must
permit the same nontrivial action.

For \(g=0\), if \(h=1\) use \(d\le3\). Otherwise Lemma 2 puts
all singleton wires at a single vertex, hence at most two. This
gives \(l\ge h/2\).

For \(g>0\), call a one-wire port clean and leave the other
ports intact. If \(d\le4\) the desired bound is immediate for
\(a\ge3\), as holds here for a cycle. Fix an output \(Y\) not
proportional to the component table. A clean port cannot have
flattening rank one: acting on another port keeps its single
direction, while acting there keeps the complementary factor, so
the common output would be proportional.

At an internal degree-one vertex with both exposed wires clean,
replace that vertex by one exposed wire at the stem. This removes
an injective map of a bit to two bits. In the two local equality
bases its image is the span of 00 and 11. Acting on a third port
keeps \(Y\) in this image. Both terms are present by the rank
observation. Comparing the off-diagonal coefficients shows that
each of the two clean actions is diagonal in its own local basis.
They induce a nonscalar action on the new wire, diagonal in the
**dual** of the removed vertex's stem basis: if the map is
\(\sum_i c_i u_i\otimes v_i\otimes w_i^t\), the induced map \(X\)
satisfies \(w_i^t X=\lambda_i w_i^t\). Applying a left inverse
preserves nonproportionality, with all other actions unchanged.

Perform one round on all such leaves, treating new wires as clean.
The leaves are nonadjacent and the number of ports after the round
is at least \(\lceil d/2\rceil\ge3\). A new leaf with two clean
wires would include a new wire. Its action would now have to be
diagonal in the local basis at this opposite-type vertex as well.
This forces a scalar just as in Lemma 2, a contradiction. Thus
in the remaining connected subgraph with \(n_i\) vertices of
internal degree \(i\), \(n_1\le2l\), \(n_3=n_1+2g-2\), and at
most \(2l\) degree-two vertices lack a clean exposed wire.

There cannot be ten consecutive distinct degree-two vertices
with clean wires. Such a path contains nine in the order
\[
                 V_0,C_1,V_2,C_3,V_4,C_5,V_6,C_7,V_8 ,
\]
where \(C,V\) mean clause and variable. Take a nonzero coefficient
of the remaining component. Fix all exterior legs and the two
side bits at \(V_0,V_8\) as in that coefficient. The equalities pin
the two connections to the exterior. The corresponding exterior
scalar is nonzero since it multiplies the inside to give the
chosen coefficient. Now satisfy \(C_1,C_7\) by their own exposed
bits. These all-ones matrices detach the inside and preserve that
same nonzero exterior scalar in every characteristic. The clean
wire at \(V_2\) supplies any input to \(C_3\). Selecting failure
at the clean wire of \(C_5\) gives an invertible matrix, so \(V_6\)
supplies any input to \(V_4\). The common actions on the clean
wires of \(C_3,V_4\) must be scalar by Lemma 2's two-site argument.
This proof concerns the physical table **after** peeling. Its new
clean wires are free coordinates, so the same pinning is allowed.

The remaining clean degree-two runs have length at most nine.
If the whole graph is one such cycle it has at most nine vertices.
Otherwise the number of runs is at most
\((n_1+3n_3+4l)/2\le6l+3g\), by their two ends. The remaining
size \(h'\) is thus at most \(60l+29g\), also valid for a single
cycle. Each removed leaf used two of
the original \(w\le h\) wires, so \(h\le2h'\). Hence
\(h\le120l+58g\), proving \(a+2-d=a-h+2g+l\ge a/128\).
\(\square\)

**Theorem 5 (simultaneous obstruction).** On the event (1), for
every partition, signing, and solution of the sliding equations,
let \(F\) be the number of physical vertices in groups where the
vertex equation is exempted or the chosen common output is
proportional to the table. Count zero tables in \(F\). Require the
edge equations between all nonexempt groups. Then
\[
          257 F\ \ge\ N/2-256(3N\log_2 s+12N)/\log_2 N .
          \tag{2}
\]
In particular \(F\ge (1/514-o(1))N\) uniformly for groups of
subpolynomial size. The same conclusion with a smaller positive
constant holds for \(s\le N^{1/2048}\).

**Proof.** Sum \(a+2-d\) over groups to obtain \(2C\).
Each group counted in \(F\) contributes at least \(-2a\).
Nonexempt nonscalar groups of size at least two contribute at
least \(a/128\) by Lemma 4. Singleton groups contribute a
nonnegative amount. Let \(H\) be the physical mass in the
nonscalar nonsingleton groups. Thus \(H\le256(C+F)\).
Two adjacent singleton groups with all three ports distinct at
each cannot both carry nonscalar outputs by the edge calculation
of [sliding channels](sliding-channels.md). These three-port
nonscalar singletons thus form an independent set of size at
most \(N/2\) by the first perfect matching. Each nonscalar
singleton with fewer than three ports contributes at least one
to \(2C\), and hence their number plus \(H\) is at most
\(256(C+F)\) by the very same sum. This proves (2). \(\square\)

**Corollary 6.** On a connected instance in the indicated size
range with the right hand side of (2) positive, any exact solution
without exemptions has a group at which every action gives
\(\lambda A\). In the *closed* contraction every list of insertions
of polynomials in this solution is equivalent to multiplying by
the product of their evaluations at \(\lambda\).

Indeed move each insertion to this group using the edge and
vertex equations, which hold also for powers. Other insertions
commute on a common port because they are polynomials in the same
operator. This also works with a zero table. Consequently a
partition of unity by orthogonal polynomial projectors has at
most one sector contributing, and a nilpotent solution acts by zero
in such insertions. This last observation does **not** exclude
deleting long nilpotent chains: that deletion is not in general a
polynomial in the nilpotent. In a representation with full local
flattening ranks on every port, the scalar propagates as an actual
scalar matrix throughout by injectivity. No such assumption is
needed for the closed insertion result.

## 4. Letting an action split at a vertex

There is a weaker additive alternative on the physical graph. Use
a matrix \(X_e\) on the variable end of every wire and its negative
transpose at the clause end. Ask that the **sum** of the three leg
actions equal a multiple of each vertex table. This allows one
action to be transmitted as a sum of the other two up to a scalar.

**Proposition 7.** Every solution on the ungrouped network consists
of scalar edge matrices, even if the local multiples may vary with
the input. If the relation is imposed only on good vertices, every
good-good edge is scalar.

**Proof.** In the local equality bases compare a coefficient with
two equal indices and the other different. Only the matrix at the
exceptional leg can contribute, so its off-diagonal entries vanish.
The same wire must be diagonal in the physical variable basis and
have the all-ones vector as an eigenvector at the clause, as before.
\(\square\)

## 5. A separate obstruction to deleting nilpotent chains

There is an effective way to handle invisible null directions without
assuming local full ranks. For an edge \(uv\) between two groups,
contract their shared port only, leaving every other half-edge open.
Let \(r_{uv}\) be the rank of this matrix across \(u|v\). It is a
rank of the composition, not a minimum of the individual ranks.

**Lemma 8.** On a pair of groups with zero common outputs for an
exact nilpotent solution, the number of singleton chains on the
port is at least \(r_{uv}\). Indeed the two spans are in the
kernels at the two ends, which pair to zero on all chains of length
at least two. In particular, on a single physical edge with two
full endpoint spans the nilpotent has two singletons if even
one endpoint has zero output.

**Theorem 9.** With high probability over the matching model,
simultaneously for every grouping of maximum size \(N^{o(1)}\)
with at most three neighbours per group, every signing and every
nilpotent solution, all but \(o(N)\) physical edges have **two**
singleton chains each. This allows exemptions containing \(o(N)\)
physical vertices. Furthermore the residual graph on these edges
has \(\Omega(N)\) branching vertices after removing leaves and
suppressing degree-two paths.

**Proof.** By Theorem 3, all but \(o(N)\) vertices are singleton
groups. Discard these exceptional vertices, exempted vertices,
and all their neighbours, costing \(o(N)\) vertices in total.
Each remaining vertex has three distinct ports. Its local equality
bases force a diagonal action, hence a zero action for a nilpotent.
Every edge still present has two singleton chains. The induced graph
has \(N-o(N)\) vertices and \(3N/2-o(N)\) edges. Stripping degree
zero or one and suppressing degree two do not decrease edges minus
vertices. Cycles contribute zero to this difference, while in the
remaining cubic multigraph each vertex contributes one half. This
proves the claim, even before adding back any other edges. \(\square\)

**Theorem 10 (arbitrary quotient degrees).** Let \(uv\) be an
edge of the quotient. Suppose the two endpoint groups together
induce a physical forest and one tree contains exposed wires at
both groups. If their common nilpotent outputs both vanish, their
port has at least two singleton chains. More generally if \(j\)
trees have such wires it has at least \(2^j\) singleton chains.
In particular on a simple graph of girth greater than \(2s\)
with **connected** groups of size at most \(s\), every nilpotent
solution has zero actions on every edge, without a degree cap.

**Proof.** Apply Lemma 8 and [hidden sums, Proposition 6](hidden-sum.md)
to each tree in the hypothesis. Ranks multiply, and every other
tree gives a nonzero factor. For connected groups, there cannot
be two wires between the same pair of groups, as they would form
a cycle of length at most \(2s\). A nonsingleton tree has two
exposed wires at distinct vertices, so Lemma 2 forces its common
output to be proportional to the table. Nilpotence makes it zero.
Each one-wire flattening has full rank two by the same tree rank
bound, hence its action is zero. A singleton group has diagonal
actions in the local bases, again zero by nilpotence. \(\square\)

## 6. Uniformity in the counting precision

**Theorem 11.** Theorem 5 and Corollary 6 hold for the original
integer tables reduced modulo \(p^P\), for **every** prime \(p\)
and \(P\ge1\), on the same event (1). The operators and the grouping
can be chosen separately at every precision. This includes solutions
that do not lift to characteristic zero. The bound concerns nonscalar
outputs in the actual ring, not just their lowest digits.

**Proof.** Work over \(R=\mathbb Z/p^P\). We give details because
intersection of tensor submodules in Lemma 1 would be delicate in
this ring. In a nonzero group table \(A=\bigotimes A_j\), peel off
the minimum valuation \(b_j\) of each physical component table.
The equation now has primitive factors \(T_j=A_j/p^{b_j}\)
at common precision \(P'=P-\sum b_j>0\), with at least one unit
entry each. Proportionality here implies proportionality before
normalization by lifting any scalar and multiplying back. Extend
each primitive column to an \(R'\)-basis using a unit entry, where
\(R'=\mathbb Z/p^{P'}\). In this paragraph the basis is on the
entire table space of a component, not on a single port.

If a common output is nonscalar, its basis expansion has a nonzero
coefficient involving a noninitial basis vector at some \(j\).
Contract all other factors against the coordinate functionals
for that coefficient. In the remaining factor this gives a
nonscalar common output: at each port expand the original joint
matrix as a sum of elementary product matrices. After contraction
each term is an ordinary one-port action times a scalar. Hence
one primitive component has a nonscalar common output, and it
sees every port. This substitutes for Lemma 1 without any division
by zero divisors.

For a tree the normalization costs nothing, by Lemma 2's construction
of an invertible path product. That proof uses unimodular local
bases and works over \(R'\) as written. For a cyclic component we
need two modifications to Lemma 4.

* When removing a leaf with two clean wires, write the table in
  those bases as \(00\otimes B_0+11\otimes B_1\). A third-port
  action keeps the output diagonal on the two wires. Thus for the
  action at either clean wire the off-diagonal entry in column \(i\)
  annihilates the full vector \(B_i\). Its **diagonal part alone**
  reproduces the same output. This suffices for the first round of
  removals. The stem table is the primitive normalization of the
  remaining physical table: the removed map and an integral left
  inverse preserve the minimum valuation. A new leaf with two clean
  wires would have on one wire an action diagonal in the dual of
  the removed site's basis. In the new site's basis this matrix is
  triangular with diagonal entries \(\alpha,\beta\) in some order
  and one off-diagonal entry \(\pm(\alpha-\beta)\). This follows
  from the change between coordinate vectors and the all-ones and
  failure vectors, possibly with a transpose or permutation.
  The off-diagonal entry annihilates the slice of its column, so
  that diagonal value can be replaced by the other one *on the
  table*. The output would be scalar. Thus the same leaf count holds.
* On the nine-site segment take a unit entry of the primitive
  remaining table. In the unnormalized table its valuation is
  exactly the removed common valuation \(b_j\). Fixing the two
  end bits and all exterior legs as before gives a product of an
  exterior integer \(c\) and an inside entry. The inside can be
  made exactly one for these same exterior choices: assign all
  internal variables by the exposed equality bits and satisfy
  every inside clause by its own exposed bit. Hence \(p^{b_j}\)
  divides \(c\), and the chosen entry shows that \(c/p^{b_j}\)
  is a unit. The two-site matrix argument therefore works at
  the entire remaining precision.

This proves Lemma 4's bound for the component obtained by coordinate
extraction. Three-port singleton groups have the same unimodular
diagonal calculation as before. Now sum as in Theorem 5. Transport
of polynomials in Corollary 6 uses only ring operations. \(\square\)

This applies also to tests on a replacement table agreeing with
the original to \(r\) digits. Reduce every local relation modulo
\(p^r\) first. At the groups charged in (2), either the relation
was exempted or the common output up to these \(r\) digits is a
scalar multiple. Terms of higher valuation can carry new information,
so a computation using divisions at precision changes still needs
separate analysis.

### Verification and scope

Run `python -B experiments/grouped_sliding.py` for [local
checks](../results/grouped_sliding.json). Direct enumeration of
open assignments checks the ordering of the path endpoints. A
separate two-port system is tested on all signings of paths with
two through six vertices and cycles of four, six and eight vertices.
The ten- and twelve-cycle examples use the two protected interior
wires in Lemma 4. For moduli 4, 8 and 9 the tests enumerate actual
two by two actions, including tables with a common nonunit factor.
The product-space identity includes missing ports.
The small graph partition tests check integer accounting, not the
asymptotic probability. None of these statements is a general
scalar running-time lower bound. A different deformation, approximate
relations, and boundary changes after more external sums remain open.
