# A local tensor test for summing all sparse corrections

This note generalizes the mechanism in [paired boundary](paired-boundary.md).
All input tables and edge pairings have bounded dimensions and polynomial
bit length. The graph is loopless cubic, with parallel edges permitted.
The results are mathematical proofs with [integer checks](../experiments/sliding_channels.py).

## 1. A test independent of the names of the states

Use a column tensor \(A_v\) at each vertex and a bilinear pairing
\(K_e\) on each edge \(uv\). Assign a square matrix \(X_{v,e}\)
to each end of an edge. The following equations are **linear** in
the entries of the matrices, and admit rational Gaussian elimination:
\[
 X_{u,e}^{\mathsf T}K_e=K_e X_{v,e},\qquad
 X_{v,e}^{[e]} A_v=X_{v,f}^{[f]} A_v\quad(e,f\ni v).
 \tag{1}
\]
Brackets indicate the leg acted on. The vertex equations need hold
only at the designated good vertices. Changing bases on the legs
conjugates the matrices and transforms the pairings contragrediently.
The tests below verify a supplied solution. A scalar identity solution
alone yields no saving.

All polynomials in one solution satisfy (1). Indeed actions on distinct
legs commute, so the rule for each power follows by induction. If a
common annihilating polynomial splits into coprime factors, their
Chinese-remainder projectors separate the scalar into sectors. Distinct
projectors on two incident legs multiply to zero after moving one
onto the other, and the same holds on the two ends of an edge. With
all vertices good and the graph connected, one sums just the globally
constant sector choices. The swap of paired boundary gives two sectors.

There is a simple obstruction at the ungrouped level. Represent each
variable by the equality tensor \(e_0^{\otimes3}+e_1^{\otimes3}\)
and each clause by \(a^{\otimes3}-b_1\otimes b_2\otimes b_3\)
with \(a=(1,1)\) and \(b_i\) the coordinate vector of its failing
bit. Use identity edges. On a weighted equality of two states, (1)
forces diagonal matrices with identical diagonals across the three
legs. Compare a coefficient with one exceptional index to kill each
off-diagonal entry, then the two constant triples. Thus on an edge
the variable forces a diagonal matrix whose transpose has \(a\)
as an eigenvector by the clause test in its own basis. It is scalar.
Connectivity propagates the scalar. This works for every choice of
signs and over every field. Finding useful sectors this way requires
changing the grouping or the underlying representation.

## 2. Nonzero nilpotent solutions and defects

Suppose the edge pairings are nonsingular and all \(X\) are nilpotent.
Choose Jordan chains on one end with \(Xe_i=e_{i-1}\), \(Xe_0=0\).
The reversed dual chains on the opposite end obey the same rule by
(1). An edge matches the same chain at both ends and indices adding
to its length minus one, denoted \(w_e\). The chains, hence \(w_e\),
depend on the current summand. A length-one chain is called a singleton.
The following support proof works over any field, including characteristic two.

**Lemma 1.** At each good vertex a nonzero coefficient satisfies
\[
                \sum_{e\ni v} i_{v,e}\le m_v=\min_{e\ni v}w_e .
\]
Indeed (1) lets one move a unit of index from any positive leg to any
other leg without changing the coefficient, giving zero if it overflows.
Move to a shortest chain until all units have arrived or an overflow occurs.

**Theorem 2.** With \(t\) arbitrary bad vertices, in every nonzero
summand at most \(3t\) good vertices touch a nonsingleton edge and
at most \(6t\) edges are nonsingletons. In the 2-core of good vertices
alone, every component other than a cycle uses only singleton internal
edges. In particular, when all vertices are good one can delete all
long chains exactly.

**Proof.** Charge a nonsingleton edge one unit, split in fractions
\(i_{v,e}/w_e\) at its ends. These are ordinary nonnegative rational
numbers regardless of the coefficient field. Each good vertex pays at
most one by Lemma 1. Let \(P\) be the paying good vertices and \(Z\)
the other good vertices. Every vertex in \(P\) touches three long
chains. Write \(a,x,y\) for the counts of long edges \(PP,PZ,P\)-bad.
Then \(a+x\le |P|\) and \(2a+x+y=3|P|\), so \(y\ge |P|+x\).
No long edge joins two vertices in \(Z\). Thus at most
\(|P|+x+3t-y\le3t\) good vertices touch long edges, and the
total charge is at most \(|P|+3t\le6t\).

In a connected component of the good 2-core, use its internal degrees
and edges only. By Lemma 1,
\[
 \sum_v m_v\ \ge\ \sum_e w_e\ \ge\
 \tfrac12\sum_v\deg(v)m_v\ \ge\ \sum_v m_v.
\]
Equality makes \(m_v\) zero at any degree-three vertex and the same
at the ends of every internal edge. A branch forces zero throughout.
The exception is sharp. On a triangle of good vertices, with one
extra bad vertex joined to each, take one length-two chain on each
edge. Put weight one at total index one at each good vertex and at
triple 111 at the bad vertex, zero elsewhere. The two orientations
of the triangle give scalar two over the integers. \(\square\)

If there is exactly one singleton per edge, this supplies a full
scalar algorithm for known bad sites. Remove them and strip the good
graph to its 2-core. The sum of \(3-\deg(v)\) starts at most \(3t\)
and decreases by at least one per stripped vertex. Thus the stripped
vertices and the residual degree-two vertices together number at most
\(3t\). Every degree-three core vertex now factors as its unique
singleton entry. Absorb fixed edge states and apply the precision
reduction of [hidden sums, Corollary 4](hidden-sum.md) on at most
\(4t\) vertices, clearing rational denominators locally. This gives
polynomial space and time \(\operatorname{poly}(n)2^{O(t/\sqrt{\log(2+t)})}\)
over the rationals. In fixed dimension the chain bases can be obtained
by elementary elimination on kernels of powers and dualization.

## 3. All positions at once

**Theorem 3.** Take tensors \(A_v+xB_v\) on \(n\) vertices. Only
\(A_v\) must pass the nilpotent test, with exactly one singleton per
edge. For arbitrary \(B_v\) and \(0\le q\le n\), all coefficients of
the final scalar up to degree \(q\) take
\(\operatorname{poly}(n)2^{O(q)}\) time and polynomial space over the
rationals. The exponent has no \(\log(n/q)\) factor. No expansion
hypothesis is used.

**Proof.** First assume each all-singleton \(A_v\) entry is nonzero
and divide out their product. In a term let the active set comprise
every \(B\) vertex and both ends of every nonsingleton edge. By
Theorem 2 a degree-\(i\) term uses at most \(4i\) vertices. For
\(S\subseteq V\), let \(P_S\) allow active vertices only in \(S\).
All exterior legs are fixed to the unique singleton. Thus \(P_S\)
factors over the induced components and has constant coefficient one.
The proof of [equation (6)](paired-boundary.md) applies verbatim with
size cap \(4q\) in place of \(q\). Products of degree \(i\) in the
log have support union of size at most \(4i\). For a connected set of
size at most \(4q\), enumerate its subsets and sum internal edge
states and local choices directly in \(2^{O(q)}\) time. Invert the
logarithm by the truncated formal exponential and restore the product.
Common denominators can be cleared before expansion, and the factorial
bound after (6) gives polynomial bit lengths. For zero singleton
entries add an indeterminate times the singleton triple to every
\(A_v\), preserving (1). Interpolate back to zero from \(n+1\)
distinct integer values avoiding the at most \(n\) bad values. \(\square\)

For integer tables **in the chain bases**, a perturbation \(x=2^r\)
therefore yields precision \(p\) with \(q=\min(n,\lfloor(p-1)/r\rfloor)\),
for \(p,r\ge1\). With \(p=O(n)\), the target time follows if
\(r=\Omega((\log n)^{11/20})\). Denominators of basis changes must
be accounted for before using this corollary. In particular, the test
does not by itself provide such an approximation for arbitrary SAT.

### Finite audit

Run the paired script first and then the sliding script from the
research directory. The latter checks the ungrouped obstruction on
all eight signs, searches the linear system on the actual pair tables,
compares full contractions against restricted logarithms, and tests
the cycle exception. Its examples with nilpotent actions are synthetic
signed tables. The paired SAT formulas use the projector case. Both
notes are separate from the Lean width proof.
