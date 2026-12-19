# Several consecutive binary digits after the kernel cancellation

This continues [Positive four, Theorems 5–6](positive-four.md).
The input is a simple four-regular graph with $d$ vertices,
$A$ its adjacency matrix, $\nu$ the nullity of $I+A$
over the binary field. The sum $P$ is (1) there. Write
$g=\lceil \nu/4\rceil$. All exponents below use base two.

**Theorem 1.** For every $1\le h\le d$ one can compute
$$
             2^{-d-g}P \pmod {2^h}
$$
deterministically in time
$$
             2^{\nu+O(h\log(2+d/h))}\operatorname{poly}(d).    \tag{1}
$$
The first implementation uses up to the same space. No
divisibility of $\nu$ by four is required. The procedure uses
actual signed integer coefficients with odd denominators, so the
output includes carries between all these digits.

## 1. Isolate the genuinely overlapping edges

Use $a=6807,\ q=(5043/a^2)^2,\ \eta=(a/5043-1)/4,$
$m=(1+q)/2,\ w=\eta q^2$. These are units at two. Work
modulo $2^{g+h}$ on $P/(2^d a^{2d})$ until the final step.
As in the earlier proof, fix the union $D$ of components
with two or more edges in the marked subgraph. Write
$b=|V(D)|,\ c=2|D|-b$, so $b\le3c$ and $|D|\le2c$.
The prefactor is $2^c\eta^{|D|}q^b$. On the remaining
vertices we need the ordinary unsigned sum of matchings, with
weight $w$ per edge and $m$ per unmatched vertex.

Append an isolated vertex of uncovered weight one if needed
to make the remaining order $n$ even. Number positions anew.
Use exterior generators $e_i$, so $e_i^2=0$ and distinct
generators anticommute. Write $[{\rm top}]$ for the coefficient
of their product in increasing order. Even forms commute.
For an available edge $f=ij$, $i<j$, let
$$
 Y_f=(-1)^{j-i-1}w e_i e_j,\qquad
 C=\sum_{i<j}m_i m_j e_i e_j +\sum_f Y_f .
$$
Here $m_i=m$ except at the isolated padding vertex.
Use $\exp(C)=\prod_{i<j}(1+C_{ij}e_i e_j)$ with no
division in the residue ring.

For a set $B$ of mutually vertex-disjoint edges let
$H_B$ be its crossing graph. Its vertices are the edges of
$B$, and two are adjacent exactly when their endpoints
interleave. Put
$$
 \gamma(B)=\sum_{\substack{L\subseteq E(H_B)\\(B,L)\ {\rm connected}}}
                    (-2)^{|L|},\qquad
 Y_B=\prod_{f\in B}Y_f .
$$
The following expression is exactly the unsigned matching sum:
$$
  [{\rm top}]\ \exp(C)
       \prod_{B:\,|B|\ge2}(1+\gamma(B)Y_B).                    \tag{2}
$$
Indeed in $\exp(C)$ a fixed ordinary matching contributes its
unsigned weight times minus one to the number of crossings,
as proved in Positive four. The same rule holds if some edges
are forced by exterior multiplication, since their own terms
in the exponential now vanish. Choose any subset of crossings
of this matching and multiply by $-2$ per choice. Its nontrivial
connected components give precisely the selected factors in
(2). Incompatible selections vanish by repeated generators.
Summing over the subsets removes the crossing sign.

For $|B|=j$ one has $2^{j-1}\mid\gamma(B)$. To compute
the coefficient, put $U(B)=(-1)^{|E(H_B)|}$ and fix any
edge $f\in B$. Splitting off its connected component gives
$$
  \gamma(B)=U(B)-\sum_{f\in S\subsetneq B}\gamma(S)U(B\setminus S).
                                                               \tag{3}
$$
In particular $\gamma(\{f\})=1$. This costs $3^j$
times a polynomial by subset tables. One must keep an entire
connected component of marked crossings when an edge participates
twice. Treating its two appearances as independent exterior
factors would incorrectly give zero.

## 2. Keep the kernel and very few other directions

By elementary congruences over the odd-denominator ring,
write $C$ in a new basis as
$$
 C=\sum_{i=1}^{(n-r)/2} u_i p_i p'_i + C_0 ,
 \quad u_i\text{ odd},\qquad C_0\in 2\bigwedge^2 K,             \tag{4}
$$
where $K$ has dimension $r$. Keep the determinant of the
substitution from old to new generators. Divide the final top
coefficient by it. To obtain (4), move any odd coefficient to
the first pair and absorb its two incident rows by adding
linear combinations of the remaining generators to those two.
The rest is a form on the other generators. Continue until
there is no odd entry. This only uses permutations, shears and
odd inverses. Modulo two, $r$ is exactly the nullity of the
coefficient matrix of $C$.
Before deleting $V(D)$, that nullity is $\nu$, by the
kernel argument in Positive four. Deletion restricts a principal
matrix, with at most one dummy position changed, so
$$
                \nu-b\le r\le \nu+b+1 .                       \tag{5}
$$
For the lower bound, take kernel words vanishing on the
deleted vertices, retaining even parity and padding by zero.

Call the pairs in (4) unit pairs. Choose exactly which unit
pairs are **not** taken from the exponential in (4), say $l$
of them. They and all $r$ kernel generators must be filled by
the other factors. Project every such factor onto these $r+2l$
generators by setting the others to zero. Multiply by the product
of the omitted generators' unit coefficients $u_i$ for the
pairs that were taken. Order each pair consecutively, so moving
a whole pair past any selected generators gives no extra sign.

Let $z$ be the number of quadratic terms used from
$\exp C_0$, and $j_1,\ldots,j_t$ the sizes of the selected
crossing components. A top contribution has
$$
 2z+\sum_i 2j_i=r+2l,\qquad
 \lambda=c+z+\sum_i(j_i-1)
$$
as a degree identity and a guaranteed valuation, respectively.
Put $\rho=4(g+h-1)-\nu$, so $0\le\rho\le4h-1$.
A nonzero contribution at the working precision requires
$$
 \begin{split}
 \rho\ \ge\ 4\lambda-\nu
 &=4c+r-\nu+2l+2z+\sum_i(2j_i-4)\\
 &\ge c+2l+2z+2\sum_i(j_i-2).                                \tag{6}
 \end{split}
$$
This is the saving. Arbitrarily many **single crossings**
($j_i=2$) remain legal, even when their number grows linearly
with $d$. All other components together use at most
$3\lfloor\rho/2\rfloor$ edges, since $j\le3(j-2)$
for $j\ge3$. At most $\lfloor\rho/2\rfloor$ unit pairs
must be retained. For $h=1,\ 4\mid\nu$, all terms on the
last line vanish and one just projects single crossings into
the original kernel.

## 3. A computation with a short modulus

Enumerate $D$ using at most $2\rho$ of the $2d$ edges,
and then choose at most $\lfloor(\rho-c)/2\rfloor$ unit
pairs. For each choice compute (2) on the projected generators.
Apply the quadratic factors of $\exp C_0$, then all single
crossings, then enumerate the larger factors one at a time
using $3\le j\le 2+\lfloor(\rho-c-2l)/2\rfloor$.
There are $2^{O(h\log(2+d/h))}$ choices in these enumerations,
by the binomial sum bound with the total size capped at the
ground set size. Computing (3) on each costs $2^{O(h)}$.
One may enumerate sets of edges of a prescribed size and skip
those sharing endpoints.

For a dense exterior array on $N=r+2l\le\nu+O(h)$ generators,
wedging with a linear form requires $O(N2^N)$ operations:
insert each absent generator with the sign of the required
shuffle. To multiply by $1+\gamma Y_B$, retain the original
array, wedge a copy with the $2j$ projected linear forms in
order, scale, then add. This avoids expanding a product into
$N^{2j}$ terms. The time bound (1) follows. The arrays and
(3) use $2^{\nu+O(h)}\operatorname{poly}(d)$ space.

In fact coefficient arithmetic on the projected arrays requires
only $h$ bits after scaling. Store a coefficient of degree $k$
divided by $2^{\lceil k/4\rceil}$. It is integral locally at
two because every whole factor contributing degree $k'$ has
valuation at least $\lceil k'/4\rceil$, and ceiling is
subadditive. On multiplying by a nonconstant term of degree
$k'$ with scalar $2^v a'$, use its linear forms without
scaling and apply the extra shift
$$
          v+\lceil k/4\rceil-\lceil(k+k')/4\rceil\ge0 .
$$
This shift is applied to the completed term, never to a partial
sequence of wedges. At the end restore the prefactor, multiply
by the selected unit weights, inverse determinant and $a^{2d}$,
and shift by $c+\lceil N/4\rceil-g$, nonnegative by (5).
These instructions work modulo $2^h$ throughout, using the
parity of each pivot to select it. In (4) compute the even
remainder to one extra bit if dividing by two. Coefficients
in (3) may instead be computed exactly. This proves Theorem 1.

## 4. Polynomial space by summing the signs a second time

**Theorem 2.** Bound (1) holds in polynomial space as well.

For a fixed projected problem of dimension $N$, fix a canonical
order of its factors, and of the linear forms inside each term.
Each factor offers either 1 or a scalar times an ordered product
of linear forms. A choice of total degree $N$ expands into
words of length $N$ on the projected coordinates. We need
the weighted sum over permutations with their signs.
Use inclusion-exclusion over the allowed alphabet $U\subseteq[N]$
with coefficient $(-1)^{N-|U|}$. This enforces surjectivity
and hence distinctness at length $N$.

For any resulting word $w$, including those with repeats until
they cancel, let $i(w)$ be its inversion count. Use the integer
identity
$$
     (-1)^{i(w)}
      =\sum_{j\ge0}(-2)^j\binom{i(w)}j .
$$
Only $j<h$ is needed after the degree scaling. A chosen set
of inversions has at most $2j$ distinct **positions**. For
each position set $S$, enumerate all assignments of **distinct**
letters in $U$ to $S$. This is valid because nonpermutations
cancel even if assigned weight zero for repeated letters on
$S$. The multiplicity is the number of $j$-subsets of
inversions in this prescribed subword using every position in
$S$, found by inclusion-exclusion over subsets of $S$.
Sum the remaining positions independently from their respective
linear forms on $U$. A length-indexed dynamic program scans
the factors. It skips each factor or appends its entire term
using the shift in Section 3. The start index is the current
length, so every prescribed position is read exactly once.
Keep only degree $N$ at the end.

The direct enumeration of prescribed letters may cost
$d^{O(h)}$, which is too expensive for growing $h$.
The following regrouping removes the extra factorial.
Instead of assigning distinct letters to the positions first,
fix their set $T\subseteq U$ and recompute the scan with
the prescribed letters assigned **in scan order**, tracking the
subset of $T$ used so far. For each $Q\subseteq S$ in
the above inclusion-exclusion, prescribe the letter set
$T_Q\subseteq T$ used at positions in $Q$, with the same
cardinality. When a position in $Q$ receives a letter,
increment the inversion count by the number of already used
letters from $T_Q$ larger than it. At the end weight by
the binomial coefficient of this count over $j$, and by
$(-1)^{|S|-|Q|}$. Positions in $S\setminus Q$ use exactly
the other letters. This gives the correct multiplicity even
if two selected inversions share a position.

For clarity, the subset scan itself must also use polynomial
space. View it as a layered path sum, with ordinary transitions
at unconstrained positions and a subset increment at every
constrained position. Split the scan at its middle **constrained
position**, not halfway down the list of factors. Enumerate
the set of letters used in the left half, and the scan state
at the split. The inversion count between the halves on $Q$
is determined by the split of $T_Q$, and can be included by
multiplying the two inversion polynomials by a monomial.
For a scan with $s'$ constrained positions the letter subset
cost per split is at most $2^{s'}$. Their geometric sum along
a recursion path is $O(|S|)$ in the exponent.

One detail is important for the other split costs. The list of
all factors might be exponentially long. First separate the
large components, those with $j_i\ge3$, from the factors of
degree at most four. Enumerate their **union** of at most
$3\lfloor\rho/2\rfloor$ real edges, requiring it to be a
matching. The coefficient of the product of its edge forms
is the sum over partitions into blocks of size at least three
of the products of $\gamma$ on the blocks. Compute it by
inclusion-exclusion on allowed edges: take the product of
$1+\gamma(B)x^{|B|}$ over all eligible subsets of the
allowed union, extract degree equal to the union size and
require coverage. This enforces a partition. The product uses
a univariate array. Use (3) in polynomial space by the alternative
calculation below. Thus the full exceptional union can be
appended in fixed edge order as a single mandatory term.
There is no factorial from ordering its components, since edge
forms have even degree. Skipping this term is forbidden except
for the empty union. Each partition of a union of $b'$ edges
contributes a multiple of $2^{\lceil 2b'/3\rceil}$, so use
this guaranteed valuation when scaling. The union bound on
size retains every surviving partition. It is harmless to
include additional partitions of a retained union.

For (3) in polynomial space, the coefficient linear in $x$ of
$$
    \sum_{F\subseteq E(H_B)}(-2)^{|F|}x^{\#\mathrm{components}(B,F)}
$$
is $\gamma(B)$. At integer $x=0,\ldots,|B|$ the polynomial
is the sum over colourings with $x$ labelled colours of
the product of $U$ over colour classes. For each allowed
subset $W\subseteq B$, take the $|B|$-th coefficient of
$(\sum_{S\subseteq W}U(S)y^{|S|})^x$ in $y$. Inclusion-exclusion
enforces coverage of $B$, hence exactly one colour per vertex.
Interpolate over the rationals before reducing the integral
answer. This costs $2^{O(|B|)}$ time, polynomial space and
polynomial bit length.

Now the scan has polynomially many states apart from its
letter subset: it needs a factor index, a length and possibly
an index within a chosen term, using an acyclic graph with
edges emitting zero or one letter. Place a split **just after**
the transition emitting the specified middle letter. Require
each left subpath to end with that emission, so there is a
unique split even across long runs of skipped factors. Segments
with at most one constrained letter are computed by ordinary
polynomial-size path sums. The extra state cost down a recursion
path is $d^{O(\log(2+|S|))}$, absorbed by
$2^{O(h\log(2+d/h))}$: for $h\le\sqrt d$ use
$\log(2+h)=O(h)$, and above this threshold use
$\log^2(2+d)=O(\sqrt d)$. The position and letter set
enumerations obey the same binomial bound. All choices are
streamed, and the inversion polynomials have polynomial
degree. This proves Theorem 2.

### A shorter sign formula used in the implementation

In fact neither the inversion polynomials nor $T_Q$ are
needed. Write $L=\min(N,2h-2)$. For every permutation $w$,
$$
 \mathrm{sgn}(w)\equiv
 \sum_{k=0}^L b_k\sum_{|Q|=k}\mathrm{sgn}(w|_Q)\pmod{2^h},
 \qquad b_k=\sum_{i=0}^{L-k}(-1)^i\binom{N-k}{i}.               \tag{7}
$$
Indeed, on a subset $S$ the alternating subset difference
of the restricted sign sums exactly the choices of inversions
covering $S$, weighted by $(-2)^{\#\text{choices made}}$
where the exponent counts the chosen inversion pairs. It is
divisible by $2^{\lceil|S|/2\rceil}$. Sum the differences for
$|S|\le L$ and interchange the sums to get (7).

For each $Q$ and allowed alphabet $U$ prescribe only the
set $T\subseteq U$ used bijectively at $Q$. In the recursive
scan the sign across a split is minus one to the number of
inversions between the left and right letter sets. Every
unconstrained letter is summed over $U$ independently.
The final inclusion-exclusion over $U$ eliminates repeated
letters. This implements the same space and time bounds.

## 5. A direct link back to independent modes

For $h=1,\ \nu=4s$, the projected problem after (6) is
just the coefficient of the full product in the square-free
algebra over the binary field of
$$
    \prod_{\text{crossings }\{ij,kl\}}
                (1+L_iL_jL_kL_l),
$$
where $L_i$ are the coordinate forms of kernel words. Here
one must also impose that exactly $s$ crossing factors supply
a nonconstant term, which follows automatically from degree.
For $h>1$ the signs and lower-degree factors matter. Formula
(7) explains why tracking the full permutations is unnecessary
even though simply multiplying the same binary forms at higher
precision loses carries.

## 6. One quartic form for all deletions, precisions and carries

Fix **one** ordered binary basis of the original kernel.
Write $L_i$ for the coordinate linear forms in this basis.
Define
$$
 \Omega=\sum_{i<k<j<l:\ ij,kl\in E} L_i L_k L_j L_l
                  \in\bigwedge^4\mathbb F_2^\nu .
$$
Choose its coefficientwise zero-one lift $\widehat\Omega$
in the same order. Let $\mathcal H$ be its family of
nonzero four-subsets. Let $w_0$ be the largest number of
basis positions on the left of a prefix which belong to a
four-subset meeting the right. This parameter is computed on
the **combined** form, after all identical terms have cancelled.

**Theorem 3.** For the same digits as Theorem 1 there is a
deterministic algorithm in time
$$
    2^{O(w_0+h\log(2+d/h))}\operatorname{poly}(d)               \tag{8}
$$
and space $2^{O(w_0)}\operatorname{poly}(d)$, or polynomial
space at the cost of replacing $w_0$ by $w_0\log(2+d)$ in
the exponent. The basis and order are supplied, or any basis
and order can be used with their resulting parameter. In
particular this removes the linear dependence on $\nu$ in
(1) when a small ordered boundary is available.

**Proof.** Use (2)–(6). In a fixed projection of dimension $N$,
all factors for single crossings multiply to
$\exp(2\Psi)$, where $\Psi$ is their combined integral
four-form after dividing each nonconstant term by two.
Indeed each individual product of four linear forms squares
to zero and these even terms commute. For any four-form $F$
over the odd-denominator ring one can evaluate
$$
              \exp(2F)=\prod_{|J|=4}(1+2F_J e_J)
$$
in the monomial basis. This follows first over the rationals,
then by reduction of the integral coefficients. The expression
commutes with linear substitution.

Let $K_*$ be the subspace of the **original** kernel
vanishing on the deleted vertices. Its dimension $s_*$
is at least $\nu-b$. In the projected space it is still a
space of evaluation vectors: a word restricted to the remaining
vertices and padded by zero lies in the binary kernel after
deletion. Under the generator substitution (4) the new vector
giving those original evaluations has zero entries at every unit
pair, since the unit blocks are nonsingular. Thus it survives
every projection considered here. This gives an injection of
$K_*$ into the $N$-dimensional space of evaluation vectors.
In particular $N-s_*\le 2b+1+2l$.

On $K_*$ the restrictions of $\Psi\bmod2$ and $\Omega$
are identical. Every crossing touching a deleted vertex gives
zero and the relative order of surviving vertices is unchanged.
All remaining prefactors are odd after the division by two.
Take coordinates adapted to $K_*$ in the projected space
by binary Gaussian elimination and lift the invertible change
to the odd-denominator ring, keeping its unit determinant for
normalization. Denote the other $N-s_*$ coordinates by $Z$.

Let $R$ be the linear substitution restricting the original
$\nu$ generators to the first $s_*$ coordinates. Use any
integral lift coherent with the binary inclusion. Now
$$
             \Psi=R\widehat\Omega+2F+G .
$$
All monomials of $G$ touch $Z$, and $F$ is supported on
the first $s_*$ coordinates. Hence in
$\exp(2R\widehat\Omega)\exp(4F)\exp(2G)$ the last factor
uses at most $N-s_*$ monomials in any surviving term.
Each monomial used from the middle factor costs one extra
binary digit beyond degree scaling, so fewer than $h$
can be used. Neither assertion requires enumerating lists
of monomials.

More explicitly, fix the large crossing components by their
union as in Section 4. Along with this mandatory product, the
two exceptional quartic exponentials and $\exp C_0$ contribute
total degree $O(h)$. Here the union has $O(h)$ edges, the
extra quartics have the bounds just proved, and at most
$\lfloor\rho/2\rfloor$ quadratic terms can occur by (6).
The latter also follows by degree and valuation alone after
regrouping the quartics. Enumerate the **support** of this
exceptional product, including all $Z$, of size at most
the sum of these bounds. For each support compute its top
coefficient after projecting the exceptional factors onto it.
This uses $2^{O(h)}\operatorname{poly}(d)$ time and polynomial
space by the signed scan of Section 4 on this small support.
For polynomial space one may simply set $L$ equal to the
support size in (7), keeping the full sign. Work modulo
$2^{g+h}$ if desired. All coefficients of the four-forms
needed here are computable in polynomial time, since their
degree is fixed. There is no $d^{O(h)}$ list enumeration.

The other factor needs a prescribed coefficient of
$\exp(2R\widehat\Omega)$. For a set of $j$ requested
coordinates, expand by multilinearity. For every $j$-subset
$J$ of the original basis take the corresponding coefficient
of $\exp(2\widehat\Omega)$ times the minor of $R$ with
these rows and the requested columns. Include the exterior
shuffle sign between the two factors. This is exactly the
determinant expansion of a product of linear forms. The missing
size $\nu-j$ is $O(h)$, since $s_*\ge\nu-b$ and only
$O(h)$ coordinates are exceptional. All these sets can again
be enumerated within the binomial bound. The same original
four-form suffices in **every** such calculation.

It remains to take one specified coefficient on $J$.
Delete any four-subset not contained in $J$, then process
the others by increasing largest position, breaking ties
deterministically. A state records which live positions have
already been covered. On taking a four-subset reject overlaps,
multiply by two, and use the shuffle sign of inserting the
four new positions after the old ones. This sign is determined
by the live positions and by the forgotten positions, since
every forgotten position of $J$ was required to be covered
when forgotten. Future positions are empty. At most $w_0+1$
bits are live, including the new position at its first step.
An isolated requested position gives zero. The final state
weight is the specified coefficient. For polynomial space,
compute a transition between prescribed states over a range
of steps by splitting the range in half and enumerating the
middle state. There are polynomially many steps, so the
recursion depth is $O(\log(2+d))$ and the total time cost
is $2^{O((w_0+1)\log(2+d))}$. All remaining enumerations
use polynomial space. This proves (8). $\square$

There is an order-independent simplification. Swapping two
consecutive physical vertices $u,v$ toggles precisely
crossings between their incident edges with four distinct
endpoints. The resulting change in $\Omega$ is
$L_u L_v(\sum_{i\sim u}L_i)(\sum_{j\sim v}L_j)$, since
coincident endpoints already vanish. The kernel equations
make this $L_u L_v L_u L_v=0$. Thus physical ordering
cannot make this combined binary form any sparser. The choice
of kernel basis can change its monomial support.

### Streaming refinement

In (7) one can sum the positions of $Q$ in the scan itself.
First choose the set $T$ of distinguished letters, then
use inclusion-exclusion on subsets of the **complement** of
$T$ for all ordinary letters. Permutations have exactly
this separation. In a segment with $b\ge2$ distinguished
letters, split immediately after the $\lfloor b/2\rfloor$-th
one. Enumerate that length and the letter subset in the left
segment. Require the left segment to end at a distinguished
letter and pass any inherited final-position requirement to
the right. Segments with one distinguished letter sum over
its position in one pass. The sign between segments depends
only on the two letter sets, and the extra polynomial number
of lengths per level fits the same time bound. The implementation
uses this option by default.

## 7. Two independently ordered cycles

For $n\ge1$ use $n$ copies of the circulant on 17 vertices
with directed steps 1 and 4. Redirect the arc $0\to1$ of
copy $i$ to vertex 1 of copy $P i$, and $2\to6$ to
vertex 6 of copy $Q i$, for any two cyclic permutations
on the copies. The two orders may be chosen independently.
Write $Z$ for (1) of Positive four on this connected simple
four-regular graph.

**Proposition 4.** Here $d=17n,\ \nu=4n+4$ and there is
an explicit ordered basis with $w_0\le7$, regardless of
the two cyclic orders. The four-form itself is identical for
all those orders in that basis. Meanwhile put $X=Z/2^{18n}$.
Read both cyclic orders starting at the same copy and let
$\epsilon$ be the parity of the permutation between those
two lists. Then
$$
 X\equiv
 \begin{cases}
   4+24n,&n\text{ even},\\
   8n+16\epsilon,&n\text{ odd}
 \end{cases}\pmod {32}.                                      \tag{9}
$$
In particular the valuation of $Z$ is $18n+2$ for even
$n$ and $18n+3$ for odd $n$. For odd $n$ the two orders
can first be distinguished at bit five of $X$, and both cases
occur for every odd $n\ge3$.

**Proof.** An intact copy has kernel dimension eight. Its first
eight bits determine the rest via the equations centred at
4 through 12. A basis in hexadecimal with the least significant
bit first is
$$
 7901,\ f202,\ 1e404,\ 1b108,\ 11b10,\ 4f20,\ 9e40,\ 13c80.
$$
The syndrome in a rewired copy is supported on $0,1,2,6$
and orthogonal to the intact kernel. Values on these four
positions are free, so the syndrome must vanish there too.
The equations force each of these four bits to be constant
over all copies. The other four bits $3,4,5,7$ are free
per copy. Order the four shared bits first, then each group
of four local bits.

In block order an internal edge paired with a rerouted edge
crosses exactly when it separates the latter's one endpoint
inside the block. For a fixed copy, contributions from the two
external ends of one type therefore give the crossings with
the intact edge: its two endpoint separation indicators add
modulo two to the indicator that exactly one was separated.
A shared endpoint contributes zero to the exterior product.
For two rerouted edges of the same type the wedge is zero.
For different types the parity of crossings is zero in total.
Indeed fix a rerouted edge of the first type. Count the endpoints
of the second type strictly between its two ends. Each interior
block contributes two and the two partial blocks contribute
zero or two in total, since positions 2 and 6 both follow
positions 0 and 1. The intact edges do not cross either.
At $n=1$ the claim is immediate. Thus $\Omega$ is the sum
of the intact local forms, with the shared bits identified.
No monomial uses private bits from distinct copies. Only the
four shared and at most three earlier local positions are live.
The local monomial on all four private positions has coefficient
one by summing the 34-edge crossing pairs on the eight listed
masks. Thus the form has at least $n$ surviving monomials.

For the arithmetic statement let $B=(6807,123;41,1)$ in
row order as before. At a copy take input bits $x_1,x_6$,
row $i=x_1+2x_6$, and output targets $y_1,y_6$ at
the two successors, column $j=y_1+2y_6$. Sum the weights
of all 32 internal arcs times $B_{x_0 y_1}B_{x_2 y_6}$
over the 15 remaining bits. Each entry is divisible by
$2^{18}$. After division the resulting matrix $V$ is
$$
 V\equiv
 \begin{pmatrix}
 128&158&138&185\\232&36&65&140\\220&177&36&120\\241&34&22&128
 \end{pmatrix}\pmod {256}.
$$
This finite calculation uses $2^{17}$ words once, storing
the four terminal bits. The two successor bits always refer to
the actual successor rows. Sum products of $V$ to obtain $X$.

Let $F_{ij}=[j=3-i]$ force a flip on each wire, and put
$R=(V-F)/2$. Expand $V=F+2R$ and group by the set of
copies marked with $R$. At zero marks the answer is four for
even $n$ and zero for odd $n$. For $k>0$ marks retain
their two cyclic orders and one bit per gap giving the parity
of the number of unmarked copies. Each gap transmits the
successor's marked input bit toggled by this parity. Each
circuit has gap parity sum $n-k\bmod 2$.
Every retained assignment has exactly one completion.
For $k\le3$ the following table gives the resulting sums
before the multiplier $2^k$, reduced modulo $2^{5-k}$.

| marks | even $n$ | odd $n$ |
|---:|---:|---:|
| 1 | 12 | 4 |
| 2 | $4[p\ne q]$ | $4[p\ne q]$ |
| 3 | 0 | 0 |

Here $p,q$ are the two gap parities from the first to the
second specified mark. To verify the table fix the first cyclic
order, try the $(k-1)!$ second orders and the first $k-1$
parities on each circuit, forcing the last parity. Sum the
$4^k$ assignments of marked rows via the displayed matrix.
All 74 cases are recorded separately. At four marks the sum
is even: modulo two $R_{ij}=[i\in\{0,3\}][j\in\{1,2\}]$,
so simultaneously complementing all marked bits pairs equal
terms. This argument applies at every positive mark count.
Higher counts do not contribute modulo 32.

For two marks the disagreement of their gap parities is
independent of which is called first. Sum it over unordered
pairs modulo two. With positions counted from zero, a directed
gap parity is the difference of positions minus one, plus $n$
if the arc wraps. The position terms vanish after summation,
since each position occurs $n-1$ times in both lists.
The wraps differ precisely on inversions between the orders
when pairs are directed according to the first list. Hence
the total is $n\epsilon\bmod2$. Multiplication by $2^k$
now gives (9). $\square$

### Using this reduction at growing precision

For $1\le H\le n$, the same two ordered lists give
$X\bmod 2^H$ in polynomial space with time exponent
$$
 O\left(\log(2+n)+
     \frac{n^{7/8}+H\log(2+n/H)}{\sqrt{\log(2+n)}}\right).      \tag{10}
$$
This uses the same Boolean contraction bound as
[Phase bins](../../joint-contraction/paper/phase-bins.md). Partition **each list separately**
into consecutive bins of length at most $\lceil n^{3/4}\rceil$.
Pass the actual bit across each bin boundary. For a pair
of bins there is a fixed list of common copy names. Guess the
number $j$ of marks in that list of size $m'$, with the
sum of all counts below $H$. Encode the common subset by
$\lceil\log\binom{m'}j\rceil$ bits. Add $2j$ actual bits
for the second track's input and successor at these marks.
The second bin enforces the bits, the first bin multiplies
$2R$ using both tracks' bits. Each bin enforces the flips
along its own track at all unmarked positions. Adjacent
marks and gaps crossing bin boundaries require no exception.
Unused subset codes are rejected. This is a bijective encoding
of the terms of the truncated expansion, including their signs.

The total communication is
$O(\sqrt n +H\log(2+n/H))$ by the binomial bound. Count
guesses cost $O(\sqrt n\log(2+n))$ in the exponent. All
bin sums have polynomial bit length and can be split into
signed digits as in [Joint contraction](../../joint-contraction/paper/joint-contraction.md).
An incident bin handles $O(n^{3/4}+\sqrt n)$ bits and its
local enumeration fits the $n^{7/8}$ padding. These bounds
give (10), with direct enumeration for any small range.
In particular
$H=O(n/((\log n)^{1/10}\log\log n))$ reaches the $3/5$
time exponent **through this precision**.
At full precision the number of allowed marks can be linear.

## 8. Reproduction and limitations

Run the following from the research directory with assertions
enabled.

    python -B experiments/kernel_digits.py
    python -B experiments/kernel_two_cycles.py

The [first record](../results/kernel_digits.json) contains 34
graph/precision checks against full vertex enumeration at up
to 17 vertices and precision up to five after the guaranteed
shift. Fifteen also run the polynomial-space scan. The sign
identity is checked on all permutations of lengths one through
seven at five precisions, 29,565 checks. For six mutually
crossing edges the connected coefficient is $-512$ and the
sum allowing partitions into blocks of size at least three
is $-352$. The tests include nonzero three- and four-edge
components, dummy vertices, and nullities two and six. This
implementation favours direct finite verification. In particular,
the polynomial-space scan has substantial recomputation costs.

The [second record](../results/kernel_two_cycles.json) includes
the full transfer integers and the 74 residue calculations.
For a fixed first order, it tests every second order through
five copies and three samples per size from six through eight,
43 cases in all. It computes the original kernel dimension,
checks all listed basis vectors, and compares the combined
four-form with the sum of intact local forms and with a
random physical reordering. A signed boundary scan checks
the leading coefficient. Full two-track sums are compared
with flip-defect enumeration through precisions two to five
and with (9). Only the one-copy case also enumerates all
physical vertex words. The two-track sums for larger sizes
use exact interior contraction. The tests exercise the
combined form and its ordered scan, not an end-to-end
implementation of every exceptional minor of Theorem 3 or
the asymptotic Boolean contraction procedure in (10).

The results are mathematical proofs with finite integer checks,
outside the Lean width theorem. In particular, (8) does not
bound the ordered boundary for arbitrary graphs, and small
ordered boundary alone does not remove the dependence on
precision. For the full integer, already the all-zero word
has weight $6807^{2d}$. Even after dividing out the
guaranteed binary factor one still needs linearly many bits
by size alone for direct binary reconstruction. The open
issue is summing configurations with linearly many marked
positions while retaining the joint order information.
