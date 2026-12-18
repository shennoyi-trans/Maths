# What a joint sum must close before an exact ring compression

This note concerns the **original** cubic bipartite incidence graph
with equality vertices on the variable shore and signed ternary
clauses on the other. It applies to arbitrary forbidden triples.
The positive construction is in [closed reads](closed-reads.md).
We describe a limitation on how far it extends. All arguments are
over the integers unless stated otherwise.

A patch selects some vertices and some edges between them to
contract. All unused half-edges are exposed **independently**, even
when their opposite ends also belong to the patch. Mark a subset
of exposed legs as terminals. Flatten the boundary table with these
legs indexing the rows. We say the rows have an integral right
inverse if integer linear combinations of columns generate the full
integer lattice on the terminal assignments. This property survives
reduction modulo every integer. Distance is measured between the
vertices of terminal legs using contracted edges only, with infinite
distance in different components.

Call a patch sparse if each subgraph on \(v>0\) vertices has
at most \(65v/64\) edges. It suffices to check induced subgraphs.
The bound is hereditary under deleting vertices and edges.

**Theorem 1.** A sparse patch with \(t\) terminal legs at pairwise
distance at least 23 has an integral right inverse of size
\(2^t\) in the sense above. In particular two distant legs span
all four matrix entries, for every signing. If the patch has no
cycle of length at most 24, distance five suffices for two terminals.

**Proof.** A cubic equality is a sum of two simple tensors
\(e_0^{\otimes3}+e_1^{\otimes3}\). A clause is
\({\bf1}^{\otimes3}-e_a\otimes e_b\otimes e_c\).
Use one binary spin per vertex to index the summands, with vertex
weight \(1\) or \(-1\). On each exposed leg the change to its
spin basis is unimodular. Each contracted edge is a two by two
matrix of ones with just one zero. It is unimodular, and has an
all-one row and an all-one column. At the spin level an open
leg carries a copy of the vertex spin. Integer changes on the
terminal legs and on the other exposed legs independently preserve
the asserted property.

Protect the vertices supporting the terminals. The following
reductions are made **only at unprotected vertices**. Every edge
from a removed part to its complement becomes a fresh free leg
on the remaining vertex. The invariant is that any tensor on the
new free legs obtainable by linear combination of basis states
can be implemented by integer linear combinations on the old
nonterminal legs. More precisely the map from the removed part's
free legs onto the new legs is split surjective. Identity on
unaffected legs and composition preserve that property.

1. Remove a vertex of remaining degree zero or one. There are
   enough free legs to force either of its spins. At degree zero
   this gives a unit scalar. At degree one the two outputs are
   the two rows of a unimodular matrix, up to unit signs.
2. Remove three consecutive vertices of remaining degree two
   whose middle vertex is a **clause**. Each has a free leg.
   Set the two end spins as desired. Setting the middle clause
   spin to its all-one summand works for all four choices, for
   every signing. This particular orientation matters. A middle
   variable can have opposite forbidden values. The two cut edges
   now give a tensor product of unimodular maps up to column signs.
   Even if the outside ends are at one vertex, the two new
   half-edges act independently before that vertex is evaluated.

Keep going until neither reduction applies. Consider one remaining
connected component with \(p\) protected vertices, \(b\) unprotected
vertices of degree three and \(d\) unprotected vertices of degree
two. An all-unprotected cycle of degree two cannot remain. Each
path of degree-two unprotected vertices has at most three vertices,
as every four consecutive vertices allow the second reduction.
Suppress such paths, counting a loop twice in the degree sum.
Since protected degrees are at most two,
\[
              d\le 3(3b+2p)/2,\qquad v\le 11b/2+4p .
\]
The lower degree sum \(2v+b-2p\) is at most \(65v/32\) by
sparsity, whence \(b\le v/32+2p\) and \(v\le(960/53)p\).
In particular no component without a terminal survives.

For \(p\ge2\), use the stronger degree count that every protected
vertex in such a component has degree at least one. Then
\(b\le v/32+p\), so \(v\le(608/53)p\).
The balls of radius 11 around the protected vertices are disjoint
under distance 23, and a path to any other protected vertex
shows that each has at least 12 vertices. This is impossible.
With two terminals and girth greater than 24 any remaining
two-terminal component is a tree by the size bound. Its only
possible leaves are the two terminals. It is thus a path with
at most three interior vertices, which distance five excludes.

In a one-terminal component an isolated vertex immediately gives
both basis states. Otherwise \(v\le608/53\), and hence there
are at most \(v\) edges. A tree cannot have only one possible
leaf. The component is a cycle or a cycle with one path to the
protected vertex. In either case the cycle has length four by
the path bound and bipartiteness. The distinguished cycle vertex
(terminal or attachment) must be a variable, since otherwise
the other three vertices allow reduction 2. Let the two adjacent
clauses be fixed via their side legs, as can the opposite
variable. With both clause spins zero this gives the all-ones
weight at the distinguished variable. With one spin one, the
other zero and the opposite variable set to the former clause's
forbidden bit, we obtain a signed basis vector there. These
two vectors form an integral basis. If there is a path to the
protected vertex, propagate them along it by unimodular edge
matrices and diagonal signs, summing the free side legs against
ones in the spin basis. This proves the last case and the theorem.
\(\square\)

### Typical incidence graphs, without a sign assumption

**Corollary 2.** There is an absolute \(\delta>0\) such that with
probability tending to one for three independent uniform perfect
matchings on \(n+n\) vertices conditioned on simplicity, **every**
patch of at most \(\delta n\) vertices satisfies Theorem 1. The
statement holds simultaneously for all literal signs, choices
of internal edges and choices of separated terminals. For instance
\(\delta=2^{-640}\) suffices.

For \(v\le\delta n\) fix a set of \(v\) vertices and consider
the at most \(3v\) labelled matching edges starting on its left.
The probability that a specified \(j\) of them end inside is at
most \((v/n)^j\), by sampling without replacement separately
in each matching. Taking \(j=\lfloor65v/64\rfloor+1\), the union
bound over sets and choices is at most
\[
 \binom{2n}v 2^{3v}(v/n)^j
       \le [16e(v/n)^{1/64}]^v .
\]
The base is less than \(1/2\) throughout, and for fixed \(v\)
goes to zero. Summing by splitting at \(\sqrt n\) gives \(o(1)\).
Conditioning costs only a constant by the two forbidden-board
argument in [top annulus](top-annulus.md). The claim follows by
heredity. The very small constant here is for a uniform statement,
not an estimate of the practical onset.

### Consequences for the ring method

**Corollary 3.** Suppose the graph has the property in Corollary 2.
Use any disjoint connected patches of size at most \(\delta n/24\)
as the successive transfers in a ring. Consecutive patches share
one distinguished binary wire, with distinct incoming and outgoing
legs at each patch. All other half-edges between patches are still
exposed separately. Even if invertible bases are chosen independently
on every distinguished wire, no 24 consecutive distinct patches
can all be upper triangular on every assignment of their other
ports.

Indeed contract the 23 distinguished links **only**. The two
remaining terminals are at distance at least 23, including when
the first and last patches are actually neighbours across another
edge. Their table spans all four entries integrally. Left and
right invertible changes preserve the span and internal basis
changes cancel. Products of upper triangular matrices cannot have
this property. Over a ring modulo \(2^P\), one may also reduce all
bases and the right inverse modulo two. With girth greater than 24,
six consecutive patches suffice by the last clause of Theorem 1.

In fact for a closed ring of \(q\ge24\) such patches there are
at least \(2^{\lfloor q/24\rfloor}\) nonzero **formal state paths**
in any such bases, even over the binary field. Split the ring into
chunks of 24 through 47 patches. For this version require size at
most \(\delta n/47\) per patch. For each choice of the states on
the chunk boundaries, the matrix entry of every chunk is a
nonzero function of its other exposed legs. These functions have
disjoint arguments, so their product is nonzero. Pick an assignment
with nonzero product, and expand each entry over the states inside
the chunk. Some path must contribute. Over the integers the same
reasoning works over the rationals, and for invertible bases at
finite binary precision it works by reduction modulo two.
The assignments for different paths need not coincide.

For example if all \(2n\) vertices are so covered by rings of
length at least 24 and maximum patch size \(s=o((\log n)^{11/20})\),
the log of the number of surviving paths is \(\Omega(n/s)\).
Enumerating each such path individually already exceeds the target.
There is no inference about an algorithm that sums paths jointly
or connects the non-ring pairs first.

**Many ports.** In any sparse patch with \(a\) exposed legs,
one can greedily select at least
\(a/(3(1+3(2^{22}-1)))\) terminals as in Theorem 1. A ball of
radius 22 in a subcubic graph has at most \(1+3(2^{22}-1)\)
vertices. Moreover \(a=3v-2e\ge31v/32\). Thus even in patches
with cycles, the indicated flattening contains \(2^{\Omega(v)}\)
independent rows with an integral right inverse. This is a
statement about open responses. The [companion construction](closed-reads.md)
performs a physical sum before its test and involves denser patches.
