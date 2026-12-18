# Pairing two complete sums on arbitrary signed cubic incidence graphs

Use the undeformed counting point. Let \(G=(C,V,E)\) be the
incidence graph with \(n\) clauses and \(n\) variables, and \(b_{ix}\)
the forbidden bit at occurrence \(ix\). Write \(Z\) for the count.
The following method keeps the actual signed constraints. A fixed
set of differing **variable** values alone does not yield the rule.
Include clause expansion spins as well.

## 1. Only a component orientation remains

Expand each clause by inclusion-exclusion, using a binary
selection spin \(s_i\). For \(w=(s,X)\) set
\[
 A(w)=(-1)^{\sum s_i}\prod_{ix\in E}[s_i=0\ \text{or}\ X_x=b_{ix}].
\]
Thus \(Z=\sum_w A(w)\). The paired polynomial on all \(2n\)
vertices and its Fourier specialization are
\[
 P(t)=\sum_{u,w}A(u)A(w)\prod_{j:u_j\ne w_j}t_j,\qquad
 P((-1)^\alpha)=\left(\sum_w(-1)^{\alpha\cdot w}A(w)\right)^2.
\]
In particular \(P(1)=Z^2\). No average over a random wiring or signs
enters this identity.

**Theorem 1.** Fix the difference set \(D\) and denote by \(c(D)\)
the number of components of \(G[D]\), including isolated vertices.
The coefficient of \(t^D\) is zero unless both tests pass.

1. Inside \(D\) the system
   \(u_i\oplus u_x=1\oplus b_{ix}\) on every edge is consistent.
2. Outside \(D\) every clause adjacent to \(D\) has common spin
   zero, and every variable adjacent to \(D\) has common value
   \(b_{ix}\) for every incident differing clause \(i\). These
   requirements are jointly consistent.

On passing, pin the specified common values. On the induced
complement use the ordinary unsigned constraints
\([s_i=0\ \text{or}\ X_x=b_{ix}]\). Let \(R(D)\) count their
solutions with pins. Then
\[
               [t^D]P=(-1)^{|D\cap C|}2^{c(D)}R(D).             \tag{1}
\]
These conditions are sufficient for a nonzero integer coefficient,
since all remaining clause spins may be zero.

**Proof.** Both spins flip on an internal edge of \(D\). Exactly
one copy has clause spin one, fixing the variable in that copy.
This is precisely the first comparison. Hence each component
has two orientations by propagation. Only one spin flips on a
boundary edge. Its two values force the common endpoint as in
test 2, independently of the orientation. On the complement
signs square to one. Each differing clause contributes minus one.
This proves (1). \(\square\)

For fixed \(D\), eliminate all common clause spins incident with
a mismatched pinned variable by setting them to zero. Remove
satisfied tests and all pinned vertices. Every remaining unpinned
vertex at distance two from \(D\) has lost an edge. Sum out
vertices of degrees zero and one and contract degree-two paths
with their actual matrices. A surviving component has at most
as many branching vertices as there were vertices at distance
at least three from \(D\). Here distance to the empty set is
infinite. By [Hidden sum, Proposition 5](hidden-sum.md) this
bounds the residual scalar exponent for fixed \(D\). In particular
every radius-two dominating \(D\) has a polynomial-time coefficient,
even for \(|D|=\Theta(n)\) and on arbitrary cubic inputs.
This pointwise calculation alone would leave too many sets.

## 2. A full band that can be summed without listing difference sets

Write \(N=2n\). Fix one solution of the comparison system on
\(G[D]\) extended to an arbitrary binary string \(x\) on the
whole graph. All violated edges of \(x\) lie incident with
\(F=V(G)\setminus D\). Thus a nonzero coefficient with
\(|F|\le h\) implies at most \(3h\) errors in signed comparisons
on the full graph.

**Theorem 2.** For arbitrary forbidden bits, all coefficients
summed separately by \(|F|\le h\) and \(|F\cap C|\), including
the integral weights and signs of (1), can be computed in
polynomial space with time exponent
\[
 O\left(\log(2+N)+
 \frac{N^{7/8}+(h+1)\log^2(2+N/(h+1))}{\sqrt{\log(2+N)}}\right).
                                                               \tag{2}
\]
In particular no assumption about the number of short cycles,
linear dependence of comparison signs, or connectedness of \(D\)
is required.

**Proof.** Instead of choosing a canonical extension, take \(x=u\)
to be the first full word, so the second is \(x\oplus\mathbf1_D\).
There is no extension multiplicity to divide out. The common
vertices are now a marked set \(F\). Put the signed comparison
\(x_i\oplus x_x=1\oplus b_{ix}\) on every edge (here the subscript
\(x\) on a variable denotes its vertex). The total violation count
on nonzero pairs is at most \(3h\). Use the signed multiscale
filter of [Cycle pins, Theorem 6](cycle-pins.md) at cutoff \(3h\)
clamped to the edge count. Its signed graphs use the actual
physical edges. A spanning tree on each connected component
has at most the cutoff in violations on contributing words.

For explicit locality, write the physical paired edge factor as
one plus its difference from one. Its difference is zero at
every satisfied comparison with two differing endpoints. On a
word passing the filter at most \(3h\) edges violate the comparison
and at most \(3h\) touch \(F\). Thus the expansion of the edge
product through \(6h\) differences is exact. It uses the actual
edge constraints on both copies, including the boundary pins
and all common spins. The full truncated product is killed by
the filter on a failing word. Signs and both size markers are
local. The cut tree test is performed directly.

For clarity, in a connected component use connected tree bins of
size \(O(N^{3/4})\) and \(O(N^{1/4})\) tree cuts. Each marked
cross-bin edge needs a subset position and the far endpoint's two
bits. Sum all local marks and words inside the bins. For each
filter level, use a separate ordered bin-pair subset code as in
[Multiscale filter, Theorem 3](multiscale-filter.md). There are
\(O(\log(2+N/(h+1)))\) levels with \(O(h+1)\) marks each.
The signed digit and count guesses cost \(O(\sqrt N\log^2(2+N))\)
in the exponent. The oracle sees at most \(O(N^{3/4}\log(2+N))\)
bits since physical degree per level is bounded. Apply the Boolean
solver at scale the numerator of (2), up to a constant. All numbers
have polynomial bit length by counting absolute terms before
cancellation. For disconnected graphs apply the bound separately
at the local size with clamped cutoff, convolve the two marker
counts, and enumerate components below \(\sqrt N\) directly.
This proves (2). \(\square\)

For independent fair forbidden occurrence signs, the entire band
is often exactly zero. For any fixed \(x\), the errors are independent
fair bits on \(3n\) edges. Thus the chance of any nonzero term
in this band is at most
\(2^{-n}\sum_{j\le3h}\binom{3n}j\).
The result is a statement about this part of the paired sum, and
does not impose an average-case assumption on (2).


## 3. Middle densities and a different exact grouping

Sum the two clause spins before choosing the differing clauses.
For \(S\subseteq V\), let \(C_S\) count ordered pairs of satisfying
assignments differing on exactly \(S\). Thus
\(C_S=\sum_{D\cap V=S}[t^D]P\) and \(\sum_S C_S=Z^2\).
Use one orientation bit for the first copy on each variable of \(S\)
and the actual common bit outside. A literal is called successful
if its bit differs from its forbidden value. Write \(r_i\) for
the number of neighbours in \(S\) at clause \(i\).

* At \(r_i=0\) retain the clause on the common bits.
* At \(r_i=1\) keep only the OR of the two common literals. The
  differing one cannot satisfy both copies on its own.
* At \(r_i=2\) keep the OR of the common literal and the XOR of
  the two varying success bits.
* At \(r_i=3\) keep the condition that the three success bits are
  not all equal.

These are simultaneous conditions, not independent probabilities.
Let \(n_j\) count clauses with \(r_i=j\). On the common variables
the number of input occurrences left is \(3n_0+2n_1+n_2\).
On the differing variables the number left is \(2n_2+3n_3\).
Their sum is \(3n-n_1\). Even the largest possible saving here
can leave a complicated residual problem.

**Theorem 3.** For any simple cubic input, all \(C_S\) with
\(r_i=1\) everywhere have the following form. All variables of \(S\)
are free. The other \(2n/3\) variables form a signed binary-clause
graph of degree **three**. Its constraints are the remaining two
literal disjunctions. Conversely every loopless cubic multigraph
of signed binary clauses can occur as this graph. Thus the large
cancellation at every one of the \(n\) clauses in this middle
layer can retain an arbitrary cubic counting instance.

**Proof.** The incidence count gives \(3|S|=n\). There is one edge
on the two common variables per clause. To reverse the construction,
partition the edges of any such cubic multigraph into triples, append
a fresh variable per triple in the third position, and use any
forbidden signs at the fresh occurrences. This is simple in the
bipartite incidence convention, even if there are repeated edges
of the multigraph. The fresh variables are precisely \(S\).
Thus
\[
                   C_S=2^{n/3}\#\mathrm{SAT}_2(H).              \tag{3}
\]
In particular using only positive binary disjunctions leaves the
count of independent sets of \(H\), via the zero variables.
\(\square\)

There is also a completely different middle layer at \(r_i=2\)
everywhere. Then \(S\) has size \(2n/3\). The two varying positions
form a loopless cubic graph \(H\) on \(S\), with edges grouped into
triples by their common variable. Let \(p_e\) be the XOR required of
the orientation bits for the two varying literals to disagree.
For a fixed common word \(w\), retain exactly the edges \(E_w\)
whose common literal fails. The answer is
\[
 C_S=\sum_w [p\text{ consistent on }E_w]\ 2^{c(S,E_w)}.       \tag{4}
\]
Each common bit selects one of two complementary subsets of its
triple. This preserves the shared bit exactly. A cycle with odd
sum of the required parities kills the whole word. Every remaining
word counts all orientations by components, including isolated
vertices. Formula (4) follows by solving the XOR constraints.


## 4. Removing the shared triple choices in the two-difference layer

**Theorem 4.** For (4), an even subgraph \(J\) of the cubic
multigraph \(H\) is called compatible if, in every triple that
it meets, the edges it uses all have the same forbidden bit at
their common variable. Write \(E_{g,b}\) for the class with bit
\(b\) in triple \(g\). Put
\[
 f_g(J)=\sum_{b=0,1} 2^{3-|E_{g,b}|}
        [J\cap E_g\subseteq E_{g,b}].
\]
With exactly \(q=n/3\) common bits we have
\[
 2^q C_S=\sum_{J\ {\rm even}}(-1)^{\sum_{e\in J}p_e}
                               \prod_g f_g(J).                 \tag{5}
\]
There is no enumeration of the common words in (5). Factors on
the same triple are kept together even for edges far apart in \(H\).

**Proof.** For a fixed \(w\), expand each active edge test into
\((1+(-1)^{p_e+x_i+x_j})/2\) on the first-copy orientations.
Summing every orientation kills odd degrees and gives
\(2^{|S|-|E_w|}\) on even selections with the displayed sign.
Multiply by \(2^q\) and use \(q+|S|=3q\). The denominator clearing
then splits over triples as claimed. Divide only after summation.
\(\square\)

**Polynomial preprocessing.** Work with the binary cycle space,
initially on all edges. Repeatedly delete any edge that cannot
appear in an even subgraph of the remaining graph avoiding its
own conflicts. To test edge \(e=uv\), delete \(e\) and all edges
in its triple with opposite bit. Test if \(u,v\) are still joined.
Indeed an even subgraph containing \(e\) has a return path, and
a return path suffices for this one test. Deletion is safe by
induction. More generally for any fixed integer \(d\ge1\), require
survival also against each set of at most \(d\) triples. Enumerate
the at most \(2^d\) allowed-bit choices on those triples, reject a
choice excluding \(e\), and test for a return path with forbidden
edges absent. This is polynomial for fixed \(d\). Iterate to a
fixed point. The resulting graph \(H'\) contains all compatible
even subgraphs. Enumerate its cycle space in dimension
\(k=|E(H')|-|V(H')|+c(H')\) by fundamental cycles. This gives
time \(2^k\operatorname{poly}(n)\) in polynomial space. If \(k=0\)
the answer is simply \(2^{-q}\prod_g f_g(\varnothing)\).

A further reduction groups all edges having identical nonzero
coordinate functionals on this cycle space. Force such a functional
to zero whenever its class contains a conflict, then recompute.
The same operation works in any smaller binary subspace known
to contain all compatible \(J\). Membership of two edges in a
common triple with opposite bits is exactly a quadratic equation
\(\ell_e(x)\ell_f(x)=0\) in cycle coordinates. Thus one can also
take all binary linear combinations of these equations that
cancel every quadratic monomial, using \(x_i^2=x_i\), and impose
the resulting linear equations. Repeat until the dimension no
longer decreases. This second method needs only polynomial time
and may be alternated with graph deletions. It is exact to enumerate
the final subspace and evaluate (5), including its zero factors.

**A joint obstruction invisible to a single triple.** In the following
construction even after every one-triple test succeeds on certain
edges, no compatible cycle can use them. Take two parallel edges
between each successive pair of junctions with a single link
separating successive double edges in a ring. In detail let
\(a_i,b_i\) be the ends of a double edge \(P_i\), and add
\(l_i=b_i a_{i+1}\). Use triples
\((l_i,P_{i+1}^{(0)},P_{i+1}^{(1)})\). Give both parallel edges
bit one and the link bit zero. Here a single-triple test already
removes every link. To obtain the stronger example with the same
graph, use instead the triples
\[
                 (l_i,P_i^{(0)},P_{i+1}^{(1)})
\]
with bits \(0,1,1\), cyclic indices and \(q\ge3\). All link
coordinates are the same cycle bit \(h\). At \(h=1\) each pair
must use exactly one edge. Any one triple can be respected by
using edge one of pair \(i\) and edge zero of pair \(i+1\).
Two adjacent triples impose inconsistent choices. Equivalently,
writing \(x_i=[P_i^{(0)}\in J]\), both \(hx_i\) and
\(h(x_i+h)\) vanish, so \(h=0\) by one binary row addition.
All remaining double-edge choices survive independently, but
(5) still couples adjacent choices through its triple factors.
The sum is now a product of two by two matrices around the ring,
including the signs on both edges. A one-triple return-path test
alone leaves the original dimension \(q+1\).


## 5. All masks together and an odd coefficient for every cycle

Use two copies of the physical SAT instance, allowing each
occurrence \(e\) to cross between the copies if \(\theta_e=1\).
Each still carries its actual forbidden bit \(b_e\). The result
is another cubic SAT network. Denote its count by \(Z_2(\theta)\).
At zero twist \(Z_2(0)=Z^2\). The following analogue of
[Loop interaction, Theorem 10](loop-interaction.md) uses the
original clause and variable spins, with no return gadgets and
no conditions on the signs. The normalization differs.

**Theorem 5.** Write \(\mathcal C\) for the binary cycle space of
the physical graph. For \(J\in\mathcal C\) let \(B(J)\) be the
vertices not touched by \(J\). For \(F\subseteq B(J)\) let
\(e(F)\) count induced edges and recall \(R(D)\) from (1), using
zero when the exterior pins conflict. Define
\[
 U(B)=\sum_{F\subseteq B}(-1)^{|F\cap C|}
                2^{2|F|-e(F)}R(V(G)\setminus F).               \tag{6}
\]
Here \(R\) tests only common spins and boundary pins, independently
of the internal comparison consistency of \(D\). Then
\[
 2^n Z_2(\theta)=(-1)^n\sum_{J\in\mathcal C}
                   (-1)^{(\theta+b)\cdot J}\, U(B(J)).          \tag{7}
\]
Every \(U(B)\) is an **odd integer**. For a connected graph, the
dimension of any binary linear summary of the twist bits sufficient
to recover the exact count for every twist is at least \(n+1\).
This many bits suffice. Neither assertion relies on generic signs.

**Proof.** In the two-copy inclusion-exclusion sum fix \(F\), the
vertices with equal spins. Twisting a boundary edge changes no
constraint on \(F\). Inside \(D=V(G)\setminus F\) expand each
comparison as
\[
 \tfrac12\left(1+(-1)^{u_i+u_x+1+b_e+\theta_e}\right).
\]
Summing orientation bits leaves exactly the even subsets of edges
inside \(D\). Each has even size by bipartiteness. The scalar
multiplier from orientations and denominators is
\(2^{|D|-e(D)}=2^{-n+2|F|-e(F)}\). The clause sign is
\((-1)^{n-|F\cap C|}\). Interchange the two finite sums. The
empty \(F\) contributes one to (6), and for every nonempty \(F\)
we have \(2|F|-e(F)\ge |F|/2>0\). Thus there is no cancellation
of an entire character coefficient. For a shift preserving the
count for all twists, orthogonality of binary characters over the
rationals forces orthogonality to every \(J\). Conversely this
condition suffices. The cycle dimension is \(3n-2n+1=n+1\);
use the parities on a fundamental cycle basis. This proves the
summary bound, allowing arbitrary decoding. \(\square\)

All statements concern physical signs of actual lifted formulas.
The scaling in (7) is essential. Compute its right side modulo
\(2^{n+p}\) for \(p\) output bits, then divide by \(2^n\).
For all \(\theta\) exact output uses \(p=2n+1\).
The summary result is about a linear description of a *family*
of inputs. At one twist it does not give a running-time lower bound.

## 6. Eliminate all orientations and the choice of occupied cycles

A cycle in a cubic graph uses two edges at each touched vertex.
Thus each \(B=B(J)\) has \(j\) vertices on each shore. Reject a
choice of \(B\) if any vertex outside it has two or more neighbours
inside it. Put \(A=V(G)\setminus B\), and let \(P\subseteq A\)
be those vertices with no neighbour in \(B\). Form the bipartite
matrix \(M_P\) on \(P\) with entries \((-1)^{\theta_e+b_e}\)
on edges, zero off edges. Take a nonsquare permanent to be zero
and the empty permanent to be one. Then the whole \(j\) layer of
the right hand side of (7) is
\[
 (-1)^n \sum_{B} U(B)\,
              (-1)^{\sum_{e\subseteq A}(\theta_e+b_e)}
                     \operatorname{per}(M_P).                 \tag{8}
\]
A vertex outside \(B\) with one neighbour in \(B\) uses both
remaining edges. Every vertex in \(P\) omits one edge to another
vertex of \(P\). These omissions are precisely a perfect matching
and every such matching gives one even set. This proves (8).
Unlike the general return gadget calculation, no internal choice
inside \(B\) changes the matching matrix.

At \(j=0\) the signed permanent is multiplied by the all-edge sign
and \((-1)^n\). Its parity is the ordinary binary determinant.
For example for every even \(n\ge4\) take the three circulant
matchings with offsets \(0,1,2\) when \(3\nmid n\). The adjacency
matrix has trivial binary kernel, since a kernel vector repeats
with period three and a constant word in the kernel must vanish.
The top layer is odd for **every** signing and twist in these
examples. By (7), the remaining layers together must cancel it
even modulo two. Computing the top layer in isolation and rounding
it down by the normalization would lose this carry.

For \(0\le j\le d\), the signed layer totals modulo \(2^h\),
**before** the final division, take polynomial space and time
\[
 2^{O(d\log(2+n/d)+h\log(2+n/h))}\operatorname{poly}(n)
 \qquad(1\le h\le n).                                         \tag{9}
\]
Indeed enumerate \(\binom nj^2\) choices and at most \(3^{2j}\)
states in (6), with states different, common zero, common one.
Use the small-precision matching recurrence of
[Sign jets, Section 6](sign-jets.md) with the streaming correction
in [Loop precision](loop-precision.md). In (9) the zero first
term at \(d=0\) is understood. The need for the \(n\) guard bits
in the direct use of (7) prevents this low-precision estimate
from establishing the required overall time.


## 7. An integral projection on any chosen collection of cycle bits

There is an exact way to remove almost all the denominator **before**
adding different blocks. Partition the full cycle space into cosets of
a fixed subspace \(W\) of codimension \(k\), and let \(G\) have
\(c\) connected components. Thus \(\dim W=n+c-k\).
For a coset \(a+W\) let \(T_a\) be its contribution on the right
of (7), including the sign \((-1)^n\).

**Theorem 6.** For all signs and twists, \(2^{\max(0,n-k)}\mid T_a\).
In fact after replacing the common-vertex sum (6) by any collection
of its individual terms, retained consistently across \(J\)
whenever \(J\) avoids that term's \(F\), divisibility holds
term by term **in the common set**. The original normalized
answer therefore requires at most \(k\) guard bits
after exact block compression. An integral formula for each
compressed block follows below.

**Proof.** For fixed \(F\), write \(D=V(G)\setminus F\),
\(\mathcal C_D\) for the cycles supported on \(D\), and
\(L_F=W\cap\mathcal C_D\). Intersect \(a+W\) with \(\mathcal C_D\),
discarding an empty intersection. Choose any representative \(h\)
in it. The sign sum is zero unless \(b+\theta\) annihilates
\(L_F\), and is then
\((-1)^{(b+\theta)\cdot h}2^{\dim L_F}\).
Write \(r_F\) for the rank of the projection of \(\mathcal C_D\)
into \(\mathcal C/W\). The dimension formula gives
\[
 \dim L_F=n-2|F|+e(F)+c(D)-r_F .
\]
It follows that the term after scaling by \(2^{k-n}\) is
\[
 (-1)^{n+|F\cap C|+(b+\theta)\cdot h}
 R(D)\,2^{c(D)+k-r_F}.                                       \tag{10}
\]
The exponent is nonnegative since \(r_F\le k\). This includes
the empty \(D\), with \(c(D)=r_F=0\). \(\square\)

**An extra cancellation and a sharpness test.** Suppose \(k>0\).
When \(D\ne\varnothing\) every term in (10) is even. At the
empty \(D\) only the zero coset occurs and its multiplier is
\(2^k\). Thus **one more bit** always cancels. For \(k=1\)
this gives two separately integral contributions to the original
answer. More generally a compressed block modulo two after this
extra step uses only connected \(D\) projecting onto all \(k\)
bits, and the empty \(D\) for \(k=1\). This test includes the
boundary pins. A common shift in \(\theta\) annihilating \(W\)
changes the sign of each block by the character on its coset.


**Theorem 7 (sharp from two retained bits onwards).**
For a connected graph and \(2\le k\le n+1\), every coset
has valuation **exactly** \(n+1-k\) whenever \(G[D]\) cannot be
connected and project onto all \(k\) bits for a proper subset
\(D\) with odd \(R(D)\), and \(b+\theta\) annihilates \(W\).
More generally the parity of
\(T_a/2^{n+1-k}\) is independent of \(a\) for \(k\ge2\).
It is the XOR of the indicators
\[
 [G[D]\text{ connected}]\,[r_F=k]\,[R(D)\text{ odd}]\,
 [(b+\theta)\perp L_F]
\]
over nonempty \(D\). At \(k=1\) the extra zero-coset term given
above must be included.

For a useful unconditional sharpness example take \(W=0\) and
\(k=n+1\). Every coset is a single odd coefficient by Theorem 5.
For other \(k\), averaging this parity over the inequivalent twists
on \(W\) gives another exact test. Every nonempty \(D\) with
\(r_F=k\) contributes an odd number of times to this binary sum
precisely when \(L_F=W\). In this case \(\mathcal C_D=\mathcal C\).
No vertex of a connected cubic bipartite graph can be omitted:
every edge is contained in a cycle, by taking two colours in a
decomposition into three perfect matchings. Such a decomposition
follows by Hall's inequality from regularity, twice removing a
perfect matching. Thus only \(D=V(G)\) contributes, and it contributes
once. In particular for **every** choice of \(W\) with \(k\ge2\)
and every signing there exists a twist where **all** cosets
simultaneously have valuation \(n+1-k\). The bound on guard bits
is optimal for this linear grouping, uniformly in twists. All
of this follows by reducing (10) after the extra division.
The twist argument ranges over genuine two-sheet inputs, whereas
the original scalar square is at the fixed zero twist.


## 8. A sharp hierarchy at the original twist

**Theorem 8.** Fix **any** connected graph in this model, its
literal signs and the actual twist, including zero. There is a
nested chain of subspaces \(W\) of dimensions \(0,\ldots,n-1\)
such that at every step **every** coset sum has valuation exactly
\(\dim W\). For each \(2\le k\le n+1\), an odd number of
codimension-\(k\) subspaces have this property. The chain may
also be extended one step to \(k=1\) with an odd normalized
sum on at least one coset if \(Z_2(\theta)\) is odd.

**Proof.** At dimension zero the unscaled summands of (7) are
odd by Theorem 5. Suppose a subspace \(W\) of dimension \(r\)
has the stated sharpness, with \(k=n+1-r\ge3\). Pick **any**
two-dimensional plane in the quotient. The three extensions
of \(W\) by its three nonzero vectors have sums over their
zero cosets adding up to twice the old zero-coset sum plus
the sum over the preimage of the plane. That preimage has
codimension at least one, so its sum is divisible by \(2^{r+2}\)
by Theorem 6 and the extra bit. Divide the identity by \(2^{r+1}\).
An odd number of the three extensions have odd quotient. For
each of them Theorem 7 propagates that parity to all cosets.
This proves existence of the nested chain.

More generally the same zero-coset identity holds even when the
old sum is not sharp. Sum the parities of the zero-coset quotients
over **all** one-dimensional extensions. Each nonzero quotient
vector occurs once and the origin \(2^k-1\) times. The full sum
\(2^n Z_2(\theta)\) vanishes modulo \(2^{r+2}\) for \(k\ge3\).
Thus the parity of the extension count equals the old parity,
as \((2^k-2)/2\) is odd. Summing over all \(r\)-subspaces
counts each \((r+1)\)-subspace \(2^{r+1}-1\) times. Induct
from the unique zero subspace. Finally at \(k=1\) the two
quotients sum to the actual count. \(\square\)

**More structure.** For \(k\ge3\), define \(p_W(v)\) for a
nonzero quotient vector \(v\) as the parity of the zero-coset
sum of its one-dimensional extension after division by \(2^{r+1}\).
Let \(q_W\) be the parity of the old zero-coset sum after division
by \(2^r\). Then \(p_W(v)=q_W+\ell_W(v)\) for a linear functional
\(\ell_W\) on the quotient. Indeed the three-term plane identity
gives additivity after setting \(\ell_W(0)=0\).
When \(q_W=1\), exactly \(2^k-1\) or \(2^{k-1}-1\) directions
are sharp. This is stronger than simply finding one bad direction.
It also describes where to look for extra cancellation. Even
normalized sums occur in the other directions when this functional
is nonzero. Computing that functional cheaply requires more than
the parity identities alone.


## 9. Constructive extra cancellation at a fixed twist

There is a way to choose \(W\) using only graph operations and
the actual signs. Here distance between cycles is the minimum
edge distance between their vertices. Call a cycle negative if
\(b+\theta\) sums to one on it.

**Theorem 9.** Take \(r\) vertex-disjoint simple cycles at
pairwise distance at least three, of which \(s\) are negative.
Let \(W\) be their span. At this fixed twist every coset satisfies
\[
                2^{r+s}\mid T_a .                             \tag{11}
\]
When \(s=0\) the valuation is exactly \(r\) for every coset.
In particular the very first functional \(\ell_0(v)\) in
Section 8 is simply \((b+\theta)\cdot v\) on the cycle space
for connected graphs with at least three cycle coordinates.

**Proof.** In fact for the first functional use (6): on any
nonempty \(F\) the cost \(d(F)=2|F|-e(F)\) is at least two,
by simplicity for \(|F|\le3\) and degree for larger sets.
So all \(U(B)\) are one modulo four. Adding two signed terms
and dividing by two proves the functional formula.

For the general statement keep a common set \(F\) fixed in (6).
If \(F\) meets \(t\) of the chosen cycles, then the space in
Section 7 has dimension \(r-t\). All negative cycles must be
hit or the character sum is zero. We claim \(d(F)\ge2t\).
Pick one representative in \(F\) on each hit cycle. These
representatives are independent and have disjoint neighbourhoods.
Write \(u=|F|-t\). There are at most \(u\) edges from the
representatives to the other \(u\) vertices. The sum of degrees
of these other vertices within \(F\) is at most \(3u\), so
\(2e(F)\le4u\). This proves the claim. The surviving contribution
has valuation at least \(r-t+2t\ge r+s\). If no cycle is negative
then only \(F=\varnothing\) contributes at valuation \(r\), once
per coset up to sign. \(\square\)

The distance condition is sufficient, not necessary. For a fixed
representative \(a\), discard all vertices already touched by
\(a\) **outside** the chosen cycles. Inside each cycle the only
two available states are \(a\) and its toggle by that cycle.
A hit must avoid all occupied vertices in one of these states.
The test is independent across cycles for fixed \(F\), since their
vertex sets are disjoint. In particular if both states touch
every vertex of some negative cycle, that coset vanishes exactly.

**A fraction of the blocks vanish before any integer arithmetic.**
For this last condition to hold, the unique third edge at every
vertex of the cycle must be present in \(a\). Indeed when that
edge is absent the two adjacent cycle edges have equal bits and
one state leaves the vertex untouched. When it is present each
state uses one adjacent cycle edge. For an induced even cycle
whose deletion leaves the graph connected, the condition on
third edges occurs in exactly a \(2^{1-\ell}\) fraction of
cosets, where \(\ell\) is its length. The restrictions of even
subgraphs to the cut form the entire even parity subspace:
pair its selected endpoints by paths inside each connected side
and take the symmetric difference. Equal fibres and the fact
that the chosen toggles preserve the cut give the fraction.
For several disjoint induced cycles with no edges between them
whose **joint** deletion leaves a connected graph, the same
extension proof works independently. For all negative cycles
among them the surviving fraction is at most
\[
                  \prod_i (1-2^{1-\ell_i}).                   \tag{12}
\]
The probability here means uniform enumeration of blocks,
not random signs or random inputs.

For any fixed length cutoff, a greedy search finds a maximal
distance-three family in polynomial time. On high-girth graphs
packing only disjoint cycles yields \(r\le 2n/g\) when the
girth is \(g\). This limits the direct savings of (11).
The argument does not assume that one of the many individual
Fourier coefficients is zero. They are all odd. The zero blocks
in (12) appear only after toggling physical cycles jointly.


**The leading bit of every block.** Use the hypotheses of (11)
and additionally require distance at least four, or the forest
condition below. Call a vertex eligible if it is a clause, or a variable whose
three incident forbidden bits coincide. For a chosen negative
cycle \(C_i\) let \(m_i(a)\) count its eligible vertices whose
third edge is absent in \(a\). Then
\[
             T_a/2^{r+s}\equiv\prod_{i\ {\rm negative}}m_i(a)
                                                    \pmod 2.   \tag{13}
\]
Indeed equality in \(2e(F)\le4u\) requires every nonrepresentative
in \(F\) to have degree three within \(F\) and exactly one
representative neighbour. The other two neighbours must also be
nonrepresentatives. Since the representatives lie on distinct
cycles at distance at least three, these neighbours could in
principle see different representatives. The forest condition
is that the graph induced on all candidate
nonrepresentatives adjacent to one representative each is a forest
for every choice of representatives. Under distance four,
two adjacent nonrepresentatives must see the same representative,
impossible in a bipartite graph. Under the forest test they cannot
have minimum degree two. Thus \(F\) consists precisely of a single
vertex from each negative cycle. Its pin count is one exactly for
eligible vertices. On each negative cycle a vertex can be left
untouched in exactly one of the two states iff its third edge is
absent. These independent choices prove (13).

For disjoint induced cycles with joint deletion connected as in
(12), if every negative cycle has both eligible and ineligible
vertices then (13) is a nonconstant affine parity test on each
of the independent even cuts. Exactly \(2^{-s}\) of the blocks
attain the bound in (11). If some negative cycle has all vertices
eligible, all blocks gain another bit since its length and its cut
weight are both even. This last case is possible at a nonzero twist.

**A distance-three check.** In the example below there are only
two chosen cycles. Any two representatives have at most six
neighbours. A cycle of nonrepresentatives would have to alternate
between those two neighbourhoods and would require at least two
vertices in each, forming a four- or six-cycle. We check the forest
test directly on this wiring.


## 10. Low bits of a block without enumerating its cycles

**Theorem 10.** Under the distance-three hypothesis of Theorem 9
one may compute \(T_a/2^{r+s}\bmod 2^p\) for any specified coset
without listing its \(2^r\) members. For \(1\le p\le n\)
the time exponent is
\[
 O\left(\log(2+n)+s\log(2+n/(s+1))+
                    p\log(2+n/p)\right).                     \tag{14}
\]
The algorithm uses polynomial space and signed integers.

Indeed for a surviving \(F\) hitting \(t\) cycles one must have
\(d(F)-t<s+p\), hence \(s\le t<s+p\).
The crude bound \(|F|\le 2d(F)<4(s+p)\) already proves the
distance-three assertion. Enumerate \(F\) by subsets of these
sizes. Check its compatibility with \(a\) and the toggle states
as in Theorem 9. There are exactly \(2^{r-t}\) compatible
representatives when the tests pass. Use their common sign if
every negative cycle is hit, rejecting otherwise. Compute \(R\)
by enumeration on \(F\), keeping the integer power
\(2^{d(F)-t-s}\) after division. The crude bound actually gives
(14) at distance three too by concavity. We next remove the
dependence on the number of negative cycles in a more useful case.

**Theorem 11.** If the chosen cycles have pairwise distance at
least **four**, then (14) improves to
\[
                   O(\log(2+n)+p\log(2+n/p))                 \tag{15}
\]
at every \(s\), including linear \(s\). All individual cycle
lengths are allowed.

**Proof.** Fix one representative vertex per hit in \(F\) and
put \(u=|F|-t\). Among the \(u\) other vertices let \(a_1\) be
the number adjacent to the representatives. No two of these
\(a_1\) can be adjacent to each other, by bipartiteness and
separation. We have
\[
 e(F)\le a_1+\min\{3(u-a_1),(3u-a_1)/2\}.
\]
The first term in the minimum follows since the \(u-a_1\) vertices
cover the internal edges of the \(u\)-set. For the second term
subtract the \(a_1\) edges already counted from its degree sum.
Maximizing over \(a_1\) gives \(e(F)\le9u/5\).
Consequently the normalized power is at least \(t-s+u/5\).
Only \(u<5p\) and \(t-s<p\) matter.

There is no need to guess the representative on every hit.
Specify exactly the exceptional part of \(F\): all its vertices
off the chosen cycles, all hits on positive cycles, and all
vertices on negative cycles with multiple hits. This has size
at most \(2u+t-s<11p\), since a cycle with \(j\ge2\) hits has
\(j\le2(j-1)\). Every other negative cycle must supply one vertex.
If such a cycle is adjacent to the specified part, guess its
single vertex as well. At most \(3\cdot11p\) cycles are affected.
Enumerate the latter vertices as another small subset and check
that exactly one lies on each affected cycle. The affected cycles
are determined by the first subset. Reject inconsistent guesses,
and enforce the same classification on decoding so every set is
described once.

The still unspecified single vertices are isolated in \(G[F]\).
Their common spin constraints and boundary tests are local and
independent, since all their neighbours are in \(D\). Each has
normalized power zero after accounting for its required negative
hit. For each such cycle sum the signed contributions of its
eligible vertices absent from one toggle state. The allowed state
is unique. Include its twist sign relative to \(a\) and the clause
sign if applicable. Multiply these independent signed sums, the
global sign of \(a\) with \((-1)^n\), and the contribution on
the explicitly chosen vertices. This includes the checks outside
the cycles, all signs of forced toggles, the common spin count and
the normalized power on the explicit vertices. All untouched
positive cycles have already supplied their factor of two.
There are \(O(p)\) explicit vertices. Summing over their choices
and their binary common spins proves (15). \(\square\)

In particular if \(s>0\) then (15) need not enumerate even one
orientation of each negative cycle. When a local signed sum is zero,
the block can survive at this precision only if the corresponding
cycle is made exceptional or lies next to the exceptional set.
These are per-block savings. Combining exponentially many blocks
at precision sufficient to recover \(Z^2\) remains open.


## 11. Exact checks

Use Python with assertions enabled in the research directory.

~~~powershell
python -B experiments/double_spin.py
python -B experiments/twist_blocks.py
python -B experiments/negative_rings.py
python -B experiments/cycle_digits.py
~~~

* [Double spin](../experiments/double_spin.py) checks all 32640
  difference sets across 24 signed inputs through six variables,
  with 17035 zero and 15605 nonzero coefficients. Summing by
  variable difference reproduces the ordered pair counts from
  the actual SAT solution sets. For 36 double-edge rings it compares
  the component count, even-set sum and the transfer after eliminating
  the common link bit. Twelve have a further direct truth test.
  See [record](../results/double_spin.json).
* [Twist blocks](../experiments/twist_blocks.py) uses three
  circulant sizes and three signings each. It compares every
  inequivalent twist by direct physical assignment enumeration,
  Walsh inversion, the integer common-set formula and the signed
  permanent layers. It tests every positive-codimension subspace
  on each case, 9789 partitions including multiplicity across
  signings, and the affine extension rule for 6939 of them.
  See [record](../results/twist_blocks.json).
* [Negative rings](../experiments/negative_rings.py) uses two
  distance-three squares with connected exterior. The sixteen
  representative pairs satisfy the forest test. Over four signings
  it checks all 128 blocks each against complete integer common-set
  sums, and recovers the square of the truth count at zero twist.
  With both squares negative there are 30 forced zero blocks
  and 32 attaining valuation four. The two tested signings have
  32 and 41 exact zeros, respectively. The geometric criterion
  deliberately need not explain all cancellations.
  See [record](../results/negative_rings.json).

* [Cycle digits](../experiments/cycle_digits.py) compares signed
  independent one-hit aggregation with a separate three-state
  integer calculation on a bipartite prism, using two squares at
  distance four. The 18 cases at four precisions give 72 exact
  residue comparisons. The finite checker enumerates candidate
  exceptional sets before applying the power cutoff. The proof
  bounds the size needed when generating those sets directly.
  See [record](../results/cycle_digits.json).

The mathematical arguments and experiments in this note are
outside Lean. They do not give a full-precision time improvement
on arbitrary inputs.


## 12. Connected corrections remove the location entropy for short cycles

**Theorem 12.** In Theorem 11 let \(l\) be the maximum chosen
cycle length, or two if there are none. At the fixed twist the
same per-block answer can be obtained in polynomial space and time
\[
               2^{O(p\log(2+l))}\operatorname{poly}(n).        \tag{16}
\]
There is no nonvanishing or oddness assumption on any one-cycle
sum. In particular the bound for bounded length is single
exponential in the number of requested bits.

**Proof.** Contract each chosen cycle to a cell of the auxiliary
graph \(H\), with all other vertices singleton cells. Keep every
physical incidence for weight calculations. For adjacency use
the simple quotient, of degree \(O(l)\). Use sets \(F\) as in
Theorem 11. On positive cells and singletons call the empty
choice ordinary. On a negative cell an ordinary choice is a
singleton hit, including the requirement that exactly one toggle
state allow it. Other nonzero choices are exceptional. Give each
exceptional cell a marker \(x\). In particular the empty choice
on a negative cell has weight zero by cancellation. For an
exceptional pattern with \(a\) exceptional cells, we have
\[
                       a\le u+t-s\le5(d(F)-t-s).
\]
Thus degrees \(a\ge5p\) may be discarded after normalization.
Moreover the total number of chosen vertices **inside exceptional
cells** is at most \(2u+t-s\), hence at most \(10p\) on any
surviving pattern. The signs of the representative and the
global \((-1)^n\) are removed until the end.

For the following exact rational computation first work with
the true sum over all exceptional sets and add a new ordinary
state of weight \(z\) at every cell. This state has no common
vertices and carries no toggle or spin sum. It does not alter
the original allowed choices at its neighbours. For an ordinary
negative cell this amounts to an extra empty option with
coefficient \(z\), already normalized. Treat a dummy negative
cell as absent from \(s\) when calculating the power for the
non-dummy cells. Its neighbouring physical tests only see the
absence of common vertices. In particular it contributes no
negative power of two. The answer of interest is at \(z=0\).
The same degree and size bounds apply for every dummy pattern
with \(s\) replaced by the number of non-dummy negative cells.

Let \(w_i\) be the true isolated ordinary sum at cell \(i\)
(one at positive and singleton cells). The constant term of
this polynomial in \(x\) is \(B(z)=\prod_i(w_i+z)\), because
distinct negative cycles have no common edges between them.
Take \(N_H+1\) positive integers \(z>\max |w_i|\), where
\(N_H=|V(H)|\). Divide by \(B(z)\) over the rationals at
each evaluation. Interpolate back only **after** restoring
\(B(z)\). Each coefficient before division has degree at most
\(N_H\) in \(z\). This avoids division by a zero or nonunit
ordinary sum in the original problem.

For a prescribed exceptional set \(A\), the normalized weight
depends only on its closed neighbourhood in \(H\). Two parts
at distance greater than two multiply. Indeed interactions
among common vertices are on physical edges, neighbours in
\(D\) only impose the specified local pins, and the allowed
toggle is a per-cycle test. An ordinary negative cell adjacent
to the chosen set has one real vertex or the dummy state and
can be summed independently given the actual common spins of
the exceptional cells. In particular one does not enumerate
the \(O(l|A|)\) neighbours jointly. Ordinary cells away from
\(A\) cancel their denominators.

For exact truncation, give a second marker \(y\) to each
common vertex in an exceptional cell. This is important because
dropping large supports without a marker could spoil exact
factorization. Keep only degrees \(x<5p,\ y\le10p\) throughout.
Let \(P_S\) be the resulting normalized polynomial allowing
exceptions only in \(S\). Its constant term in \(x\) is one.
All its bidegrees can be computed by enumerating subsets of
\(S\), then at most \(10p\) of the \(l|S|\) physical positions
and their binary spins, and performing the independent sums
just described. For \(|S|\le5p\) this is
\(2^{O(p\log(2+l))}\operatorname{poly}(n)\).

Compute the formal logarithm through these same degrees.
For a nonempty set \(A\) put
\[
        d_A=\sum_{S\subseteq A}(-1)^{|A|-|S|}\log P_S.
\]
The coefficientwise subset inversion identity gives
\(\log P_{V(H)}=\sum_A d_A\). If \(A\) is disconnected in the
square graph \(H^2\), multiplicativity for separated parts
makes \(\log P_S\) additive and \(d_A=0\). Also
\(d_A\) starts at degree at least \(|A|\) in \(x\): a product
in the logarithm needs to cover every cell at least once to
survive the alternating sum. Only connected sets in \(H^2\)
of size at most \(5p\) need be enumerated. From any root they
are visited by walks of length at most \(10p\), using a
depth-first traversal of a spanning tree. Generate these walks
in the graph of degree \(O(l^2)\), accepting only the canonical
depth-first walk with least root and fixed neighbour order on
its visited set. This gives the desired time and polynomial space.

Exponentiate the accumulated logarithm in the truncated ring,
restore \(B(z)\), interpolate at zero, and set the two markers
to one in the resulting truncated polynomial. Multiply by the
global sign and reduce modulo \(2^p\). The two degree bounds
show the answer is exact at that precision. Arithmetic uses
polynomial bit lengths. Local sums have polynomial bit length
by counting all physical words. A common denominator for
the logarithm divides \(B(z)^{5p}(5p)!\), and powering this
bound to \(5p\) and including another factorial suffices for
the exponential. Interpolation at consecutive integers costs
only another polynomial number of bits. No modular inversion
of these denominators is required. \(\square\)

This replacement is most useful when the selected cycles
are short and the requested precision is small. It does not
remove the number of blocks from the target algorithm.


Run **python -B experiments/connected_digits.py** and
**python -B experiments/zero_ordinary.py**. These small tests
enumerate even the disconnected sets so as to verify their exact
logarithmic cancellation, and use rational series and interpolation
at positive integers. The [connected checker](../experiments/connected_digits.py)
compares 12 truncated sums against full integer blocks. In one
case the truncated sum is 55 and the full value is 159 at one
requested bit. At three bits this example already recovers 159.
The [zero-factor checker](../experiments/zero_ordinary.py)
adds six cases with one or both isolated ordinary factors zero.
Their restored block quotients are \(-34,-12\), respectively.
See [connected results](../results/connected_digits.json) and
[zero-factor results](../results/zero_ordinary.json). The tests
cover the algebraic identities, not the asymptotic running time.
