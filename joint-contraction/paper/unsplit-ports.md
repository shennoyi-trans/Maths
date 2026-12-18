# No exact local product on a thin open network

Consider a simple cubic SAT incidence network as in
[Open ports](open-ports.md), with arbitrary forbidden bits.
A patch may include any subset of internal edges among its vertices.
Expose all other legs independently, including both ends of any omitted
edge. We call a patch peelable if every nonempty residual induced
subgraph has a vertex of degree at most one or a path
variable–clause–variable on three degree-two vertices. Degrees here
and below count only edges still contracted.

Call the patch thin when each nonempty induced subgraph has fewer
than \(20v/19\) edges on \(v\) vertices. This implies peelability,
as proved below.

**Theorem 1.** Over every field, the open tensor of any nonempty
connected thin patch has rank at least two across **every**
nontrivial bipartition of its legs, simultaneously for all signings.
In particular it has no nontrivial outer product over the integers
or modulo any integer greater than one. A disconnected thin patch
has exactly its connected components as its finest product factors.

Here and throughout, products separate disjoint sets of individual
exposed indices. The claim survives invertible basis changes on
these indices. It does not impose independent inputs on a closed sum.

**Proof.** Work in the integral spin bases of Open ports. Every
exposed leg at a vertex copies its spin. A clause spin has weight
\((-1)^b\). At \(b=0\) it is compatible with either variable
spin, and at \(b=1\) each neighbouring spin must equal its specified
forbidden bit. Each internal edge matrix has determinant \(\pm1\).

First, the one-leg flattening at any specified leg has an integral
right inverse. Protect its supporting vertex from removals. A
removed leaf can supply arbitrary boundary data to its neighbour
since the edge matrix is unimodular. A removed triple can supply
arbitrary joint data on its two cut legs by setting the middle
clause spin to zero and varying the end spins. These are integer
linear combinations on free legs. The same reductions work without
any protected vertex.

Consider a stalled component with no isolated protected vertex.
Let \(p=0,1\) count its protected vertices and let \(h=0\) if
\(p=0\), otherwise let \(h\in\{1,2\}\) be the protected degree.
With \(b\) unprotected degree-three vertices and \(d\) unprotected
degree-two vertices, all chains of the latter have length at most
three. An entirely unprotected cycle would admit a triple. Suppress
the chains, counting loops twice. With \(j=|E|-v\) we obtain
\[
 b=2j+2p-h,\qquad d\le3(3b+h)/2,\qquad
 v\le 11j+12p-4h.
\]
For \(j\ge1\) this implies \(v\le19j\), contrary to thinness.
For \(p=0\) no component remains, proving peelability. For \(p=1\)
a nontrivial tree cannot have only one possible leaf. At \(j=0\)
the component is a cycle, possibly with a single tail to the
protected vertex. The cycle length must be four, since away from
the distinguished attachment or protected vertex at most three
degree-two vertices occur. That distinguished vertex is a variable,
or a triple could be removed. On the cycle, set both adjacent
clause spins to zero and fix the opposite variable. This produces
the all-ones weight at the distinguished variable. Set one adjacent
clause spin to one instead, choosing the opposite variable to match.
This produces a signed coordinate vector. These form an integral
basis. Propagate along the tail by unimodular edge matrices and
diagonal signs, summing unused spin copies with ones. An isolated
protected vertex supplies both coordinates directly. This proves
the one-leg assertion including all induced residuals.

We now record that every residual component has at least three
exposed legs. A first removal of a leaf exhibits at least two and
a first removal of a triple exhibits at least three. More precisely,
reverse any complete peeling order. A singleton without neighbours
creates three legs. A leaf attached to a component replaces one leg
by two. A triple replaces two legs of one or two components by three.
This proves the claim. We induct using the same property for all
induced residuals. A single vertex has two nonzero diagonal terms
on three legs and is inseparable.

If a leaf is present in a larger connected component, its two
exposed legs copy the same spin. Summing out one is an invertible
one-leg change on the attached residual tensor, including any sign.
It follows by induction that both spin slices are nonzero.
A product cut cannot separate the copies because their support is
diagonal with both values present. Keeping them together would
give a product cut of the residual tensor after summing one out.

Otherwise remove a degree-two triple. Name its exposed spins
\(x,b,y\) in path order. At \(b=0\) the tensor is
\(R(x,y,\ldots)\), the residual tensor with its two new legs
transformed by the invertible edge matrices. At \(b=1\) it is
\[
              -[x=u][y=v]R(x,y,\ldots).                       \tag{1}
\]
The two prescribed bits \(u,v\) can be arbitrary. Even when the
outside ends coincide, the two new legs are separately transformed.
If the residual is connected, its \(b=0\) slice forces all its
legs, including \(x,y\), to lie on the same side of a product
cut. It remains to exclude a split isolating \(b\) itself.
This follows from the one-leg integral right inverse proved above.

If the residual has two components, \(R\) is the product of
their two nonzero tensors. Fixing \(b=0\) and taking nonzero slices
of the other component shows that each component must lie entirely
on one side. Each component has both slices at its transformed
attachment nonzero by induction. If the components are separated,
fix the attachment on the side of \(b\) to its prescribed value
and choose a nonzero remaining entry there. On the other side
the two rows at \(b=0,1\) are independent by (1), since both
values of that attachment occur. If the components are together
the same argument excludes isolating \(b\).


For disconnected patches the tensor is a product and ranks multiply
after reordering legs. For the modular assertion reduce any purported
factorization modulo a prime divisor. This proves Theorem 1.
\(\square\)

**A stronger density test.** In the one-protected-vertex argument
the tail leading to the protected vertex can simply be removed.
Its bivalent vertices transport two independent vectors from the
attachment by setting their open legs to all ones in spin coordinates.
More precisely, if a stalled component has a protected leaf, follow
its path of degree-two vertices until the first degree-three vertex.
It exists since this is the only possible leaf. Delete this path
except for that attachment. In the resulting component the attachment
is the new protected vertex of degree two, all other degrees are
unchanged, and there is no new allowed reduction avoiding it.
The number \(j\) is unchanged. The same size bound now gives
\(v'\le11j+4\). Therefore **all conclusions hold under the weaker
condition** \(|E(S)|<16|S|/15\) on every nonempty subset. For
\(j=0\) the remaining cycle calculation is unchanged.

## 2. Local contractions cannot make the residual excess small

**Theorem 2.** Let \(G\) be a connected simple cubic bipartite
incidence graph on \(2n\) vertices, where every nonempty set of
at most \(s\) vertices induces fewer than \(16|S|/15\) edges.
Use the following operations in any adaptive order.

* Contract physical edges, including loops of the current quotient.
  Keep every exposed half-edge distinct.
* Apply invertible changes on an individual wire paired with the
  inverse at its other end.
* Split exact tensor products on disjoint sets of remaining legs,
  ignoring scalar units. No conditioning, addition of branches or
  rewiring identities are assumed.

Suppose every connected contracted patch has at most \(s\)
original vertices. After splitting disconnected products and
ignoring scalar units, the graph is still connected, has minimum
degree at least three and has excess (edges minus vertices plus one)
at least
\[
                       1+\frac{13n}{30}.                       \tag{2}
\]
More sharply, under \(|E(S)|\le(1+\epsilon)|S|\) with
\(\epsilon<1/15\) and girth at least \(g\), its excess is at least
\[
                   1+n-2n(\epsilon+1/g).                       \tag{3}
\]

**Proof.** All factors are actual patch tensors up to invertible
leg changes and scalar units. Theorem 1 forbids splitting any
connected patch. For a disconnected product, separating its
components merely recovers the same factors up to units, since
a nonzero pure tensor factorization is unique up to scaling over
a field. For a local residue ring the same argument uses a unit
entry of each factor, available by reduction to the residue field.
It suffices throughout to follow the nonzero reduction over a
single field. Thus with connected patches of sizes \(v_i\) and
contracted edge counts \(d_i\), every patch contributes
\(a_i=3v_i-2d_i\ge3\) remaining legs, loops counted twice.
Connectivity is preserved. The excess is exactly
\[
             1+\sum_i(a_i-2)/2
             =1+n-\sum_i(d_i-v_i+1).                         \tag{4}
\]
For \(v_i\ge5\), \(a_i-2>13v_i/15-2\ge 13v_i/30\).
For \(v_i\le4\) a tree gives \(a_i-2=v_i\), and the only cycle
possible is a square giving \(a_i-2=2\). This proves (2).
In (4) only cyclic patches contribute to the loss. Each has at
least \(g\) vertices and loses at most \(\epsilon v_i+1\).
This proves (3). \(\square\)

**Corollary 3.** In the uniform three-matching model conditioned
on simplicity, for every \(s=o(n)\), with probability tending to
one the excess remains \(1+n-o(n)\) simultaneously over all signs
and every sequence above. There is also a fixed linear scale
\(s=\lfloor 2^{-128}n\rfloor\) at which (2) holds with high probability.

Indeed for a given \(v\) the union bound in [Open ports, Corollary 2](open-ports.md)
gives \([16e(v/n)^{\epsilon}]^v\) for a violating set with at
least \(\lceil (1+\epsilon)v\rceil\) edges. At the linear scale
take \(\epsilon=1/15\) and split the sum at \(\sqrt n\).
At the sublinear scale use \(\epsilon=1/\sqrt{\log_2(n/s)}\).
Then the base tends uniformly to zero. The graph is connected with
high probability by the two-permutation union bound
\(\sum_{j=1}^{\lfloor n/2\rfloor}1/\binom nj=o(1)\) after identifying
the first matching. For each fixed even \(\ell\) the expected number
of simple cycles of length \(\ell\) is bounded by
\(2 n^\ell 3^\ell/(n-\ell)^\ell\), by prescribing vertices and edge
colours and sampling each independent matching without replacement.
Conditioning on simplicity costs a constant as in Open ports.
The same estimate holds for \(\ell\le g=\lfloor\log_3 n/4\rfloor\),
and summing gives \(O(n^{1/4})\). Markov's inequality bounds the
number of cyclic patches containing a short cycle by \(o(n)\) with
high probability, since patches are disjoint. All other cyclic
patches number at most \(2n/g\). Use (4).

The obstruction applies to attempts to meet the excess budget of
[Reset cells, Theorem 4](reset-cells.md) solely by the operations
above. Parallel links each count once per occurrence, not once
per endpoint pair. The proof gives no excess invariant after an
arbitrary sum of products or a change that mixes several wires.


## 3. Mixed signs on the other side of the obstruction

In [Reset cells, Theorem 3](reset-cells.md) retain the reset
\(U=(1,56)\) but replace **any** of the live \(D=(8,56)\)
sites by \(E=(21,56)\). The same expanding wiring works
simultaneously for all \(2^m\) choices. For \(E\) replace the
eleven masks on the same spanning tree, in the same order, by
\[
 304,\ 298,\ 292,\ 260,\ 260,\ 772,\ 1028,\ 644,\ 260,\ 260,\ 260.
\]
In the four roles change only the matching tail mask, to 1540.
These tests can be checked by substituting two free bits for a
tree edge or three free bits for a role. All other steps of the
rank proof are unchanged. With \(d\) labels \(D\) and \(t\)
arcs from \(D\) to \(E\), the residual count is exactly
\[
             969^{d-t}896^{m-d-t}878352^t .
\]
Indeed there are also \(t\) reverse arcs and their combined
factor with the forward arcs is \(631\cdot1392=878352\).
Even on the same expanding graph, fixing \(d\) need not fix
the answer. For example with \(d=2\) choose two adjacent or two
nonadjacent cells on the matching permutation graph. The former
has \(t\le1\), the latter \(t=2\), and \(969\cdot896=868224\).
This works for all the sufficiently large derangements in that proof.
Thus computing the scalar still needs actual cross-group information.

## 4. Checks

Run **python -B experiments/unsplit_ports.py**. The [checker](../experiments/unsplit_ports.py)
verifies the mixed masks, and the original-basis open table over
the binary field on every connected spanning subgraph of the
three-by-three bipartite graph with five or six edges.
These 159 graphs are trees or unicyclic. Flipping a variable
and all its free legs fixes one forbidden occurrence per variable,
and the signs on unused clause legs are free reindexings.
This gives 948 graph/sign cases and 60492 nontrivial unordered
cuts. A rank-one nonzero binary support would be a rectangle.
The [record](../results/unsplit_ports.json) includes the edge
lists and source hash. The general proof is not formalized.
