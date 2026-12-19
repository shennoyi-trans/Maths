# Closed paths from four joint SAT reads

The variables in this note are ordinary bits. Each site has one
clause $\neg x_i\lor x_{q(i)}\lor x_{p(i)}$, with two permutations
and three distinct variables. We compute the **full integer count**.
We also study a specified average of dense deformations of the matching
reads, with a single common parameter. The sites in the construction
need only cycles of length two and four in $q$.

The identity below realizes a vertex exclusion rule on **any**
multigraph with 24 sites per edge. Two ordinary, individually
nontrivial choices of path cancel. At the dense points the same
cancellation holds after a local placement average, including terms
where several rows read one column. Averaging also over whole groups
of four slots gives an exact triangular recovery of the independent
set counts by degree sum. The scalar and the polynomial versions
have different reductions in Section 5.

## 1. Local matrices and the cancellation

A layer on four sites with permutation $q$ has row $x$, column
$y$ and value
$$
 B_q(x,y)=\prod_{i=0}^3[\,x_i\le x_{q(i)}+y_i\,].
$$
In a product of layers one identifies the right word with the next
left word. A final permutation of wires closes such a network. We
always keep the four underlying bits distinct.

A useful preliminary example is the product with successive images
$1032,1032,1230,2301,2301,3012,3210$, in zero-based notation.
Its prefix ranks over the rationals are $9,4,4,4,2,2,1$.
Put $U=(2,1,1,2),V=(2,3,3,4),J=(0,1,-1,0)$, with coordinates
$00,01,10,11$. For $x$ put
$u=237(U\otimes U)-(J\otimes J)$,
$v=U\otimes J-J\otimes U$, using pairs $01,23$.
For $y=(a,b,c,d)$ put $h=20+27(a+b+c+d)+8(ac+bd)$.
Four times the six-layer product is
$$
       3u(x)h(y)+111v(x)(a-b-c+d).
$$
The last layer uses pairs $03,12$. In each pair $00,11$
have equal weights, so the weighted sum of its two bits equals
its partition function. This kills the difference, for every
external word individually. Twice the seven-layer product is
$3u(x)(39V\otimes V-2J\otimes J)(y)$, using $03,12$
on the right. Both end factors correlate their two pairs.
These finite identities are checked by the sixteen-word matrix
products in the replay. Giving each all-true clause weight two
instead makes the final rank seven. Throughout the rest of the
note the all-true weight stays at one.

### A smaller crossing

Use a four-site ring $q=1230$ with its output grouped as $02,13$.
Each pair of outputs supplies the two reads of a fresh two-site pair,
whose output then supplies another fresh pair. Each of the two
resulting output pairs goes to one input pair $02$ or $13$ of a
ring, in either order. Write $m$ for the number of rings. A ring
with its two length-two chains uses 12 variables. The directed
connection of the $2m$ output pairs to input pairs is bijective.
The internal and external matching links thus give a permutation
$p$. Even a self-return has distinct sites at its ends.

With output indexing rows, the physical pair table is
$$
 T=\begin{pmatrix}1&1&1&1\\0&1&0&1\\0&0&1&1\\1&1&1&1\end{pmatrix},
 \qquad 2T^2=UV^\top+JJ^\top .
$$
This is the unit-weight case of [Split pairs](../../joint-contraction/paper/split-pairs.md).
Each chain has rank two. Its choice of the second term is called
a passage. Reversing the output order contributes minus one for
a passage and leaves the first term fixed. The chain factors supply
a denominator $4^m$.

Let $f_i$ be the four ring reads. At a descent
$x_i>x_{i+1\bmod4}$ use the weight $f_i$, and use one
elsewhere. Sum over the ring variables $x$, multiplying $V$
or $J$ on each of the two pairs according to its outgoing
choices $u$. Put $D_i=f_i-f_{i+2}$ for $i=0,1$.
In word order $00,01,10,11$ the four answers are
$$
 H_u(f)=\big(h(f),\ 7D_0-5D_1,\ -5D_0-7D_1,\
             -f_0+f_1-f_2+f_3\big)_u.                          \tag{1}
$$
Indeed the coefficients collect the two constant words, the
three words per single descent position and the two alternating
words. Direct multiplication checks the identity on the Boolean
cube, which suffices by separate affinity. On the incoming bits
$y$ use $G_v(y)$, the product of $U$ or $J$ on $02,13$
according to incoming choices $v$. The sum at $f=y$ is
$$
 A_{uv}=\sum_y H_u(y)G_v(y)=
 \begin{pmatrix}
 2856&0&0&0\\
 0&60&-84&0\\
 0&84&60&0\\
 0&0&0&0
 \end{pmatrix}.                                                \tag{2}
$$
Thus either the ring is empty or exactly one passage enters and
one leaves. Paths cannot branch. A single ring can turn a path.

Reverse the second outgoing pair at **each** ring. With
$D=\operatorname{diag}(1,-1,1,-1)$, two consecutive rings
joined in order have
$$
          (DA)^2/16=\operatorname{diag}(509796,666,666,0).       \tag{3}
$$
The off-diagonal terms $60\cdot84$ and $-84\cdot60$
cancel. The two wires of a pair are still Boolean, and the sign
was implemented solely by a permutation of actual reads.

## 2. Closing the network

**Theorem 1.** Let $G$ be any finite multigraph with $e>0$
edges, no isolated vertices and loops counted twice in degrees.
At each edge use (3) with one lane for each endpoint. At each
vertex connect its visits in any cyclic order. With $d(I)$
the sum of degrees in a vertex subset and $c_j$ the number
of independent sets with $d(I)=j$, the resulting ordinary
SAT formula on $24e$ variables has
$$
 \boxed{ Z=\sum_{j=0}^e c_j\,509796^{e-j}666^j . }                \tag{4}
$$
The permutation stays within the two-permutation model, even on
loops and parallel edges.

**Proof.** The two outputs of the first ring go to the second
ring of its edge. Outputs of the second ring go to first rings
of the next visits of their own endpoints. Apply the prescribed
reversals at both steps. By (3), a lane has the same selection
on entry and exit. A closed vertex therefore has one common bit
regardless of its length. Adjacent vertices cannot both be one.
A loop forbids selection of its vertex. Conversely every such set
has one legal assignment of the remaining lane bits. It touches
$d(I)$ different edges, proving (4). $\square$

For one ordinary edge the count is 511128. Closing its two visits
as a single loop changes it to 509796. Unlike a first-digit
identity at an auxiliary specialization, the exclusion is exact
over the integers at the original count. Compare [Pair Gauss,
Theorem 5](../../joint-contraction/paper/pair-gauss.md) and [Square feedback](../../joint-contraction/paper/square-feedback.md).
Here the off-diagonal cancellation leaves an exactly zero double
passage and two *nonzero* equal single passages.

## 3. The shared Cauchy polynomial

Deform only the four reads entering each ring. The pair chains
are stationary. In a packet of capacity $L$, a multiple of four,
use $s\le L/4$ four-slot groups starting at slots $4a$,
$0\le a<s$. Unused columns are zero and unused rows are omitted.
For real slot bits $Y$ use the same parameter $t$ in all packets,
$$
 f_i=\sum_{j<4s} W_{ij}(t)Y_j,\quad
 W_{ij}(t)=\frac{C(t)}{(t+i-j)C'(0)},\qquad
 C(t)=\prod_{k=-L}^{L-1}(t-k).
$$
Cancel the denominator factor symbolically before evaluation.
This is the matching-read version in [Cycle pins](../../joint-contraction/paper/cycle-pins.md).
At zero the matrix is the identity. Simultaneously permute the
four rows and their matched columns by the group generated by
swapping either pair $02,13$ internally and interchanging the
two pairs. Average the **value** independently in each four-slot
group. An input reversal belongs to the fixed network. Its sign
is applied before this placement convention.

**Theorem 2.** Conditional on the entire slot word and thus also
on the actual reads, this average reduces each ring to the matrix
$$
 \begin{pmatrix}
 a&0&0&0\\0&-5b&7b&0\\0&-7b&-5b&0\\0&0&0&0
 \end{pmatrix},
 \quad a=G_{00}(Y)h(f),\qquad
 b=\tfrac12\big(G_{10}(Y)D_0+G_{01}(Y)D_1\big).                 \tag{5}
$$
The arguments of $G,D,h$ here are the local four entries of
the slot word and read vector. After the average, every edge
of (3) has only the empty and straight configurations at every
shift, with respective weights $a_i a_j/16$ and
$74b_i b_j/16$ for its two rings. This holds whether or not
the rings occupy the same packet.

**Proof.** In slot coordinates the physical $Y$'s are summed
once each. The change of variables permutes their assignment to
the original wires as well as the assignment of the output reads.
No row in another group changes its slot vector. Under the two
internal swaps, $G_{00}$ and $h$ are invariant, $G_{10}$
and $D_0$ change sign on the first swap, and $G_{01}$ and
$D_1$ change sign on the second. $G_{11}$ changes on both.
No term of (1) changes on both. The last term of (1) is invariant
under both swaps but changes sign when the two pairs exchange.
This gives precisely (5), using the pair exchange also to average
the two matched differences. These operations factor over groups
at fixed slot word. With the prescribed sign on the second lane,
the middle block is a multiple of a matrix whose square is $74I$.
This proves the claim prior to the slot sum. $\square$

For any fixed grouping one may now enumerate independent sets,
multiply the projected weights and sum slot words independently
per packet. In polynomial space the cost is
$2^{O(L+|V(G)|)}\operatorname{poly}(e,L)$, with **all**
coefficients. No assertion is made that the same projection is
valid at a single unsymmetrized placement. For example at $L=4$,
$t=1$ and one nonloop edge, the identity placements give
$1127425/9$, whereas the average gives $4687225/36$.

### Averaging placements of whole rings

Choose packet occupancies $s_P$ with $\sum s_P=2e$. In addition
to the local averages, distribute the $2e$ rings uniformly without
replacement over the real four-slot groups. This is a choice of
deformation. At zero every placement gives the same original count.
For a packet form
$$
 B_P(t,X)=\sum_Y\prod_{i\in P}(a_i+Xb_i),\qquad
 H_k(t)=\binom{2e}k^{-1}[X^k]\prod_P B_P(t,X).
$$
Here the product inside a packet runs over its $s_P$ groups.
The **same** word feeds every row there. For a fixed set with
$j$ occupied edges exactly $2j$ rings are active. Its positions
are a uniform subset of that size. Therefore the doubly averaged
answer is exactly
$$
                 \bar Z(t)=16^{-e}\sum_{j=0}^e c_j74^j H_{2j}(t).
                                                                    \tag{6}
$$
At zero the one-group pair of sums is $2856,-12$, giving (4).
For a nonzero shift one cannot in general replace the packet moment
by a product of single-group moments.

The placement convention admits full crossing packets in the model
of [Square feedback, Section 3](../../joint-contraction/paper/square-feedback.md). Use its
$M=8e$ active slots before padding, $r=2^u,a_0=2u,L=2^{a_0}$
with $u=\lfloor\sqrt{\log_2 M/64}\rfloor$, for sufficiently large
$M$. Keep the two low coordinates diagonal, and the higher
coordinates crossing as prescribed by each slot bit, using the
cyclic pair of symbols $j,j+1\bmod r$ for packet $j$, or
$j\bmod r$ on a diagonal. All four rows of a ring and their
four supplying columns have common respective labels. Each
supplying pair is the end of a stationary chain already expanded
into its two terms. Each remaining chain index is internal to the
algebraic expansion and consumes no deformed slot. The load of
each symbol per coordinate on either side is at most
$2L\lceil\lceil M/L\rceil/r\rceil\le3M/r$ for large $M$,
using full packets and a last partial one. Labels are assigned
with the placement. This does not permute owners within an
externally fixed label inventory.

## 4. Why the first surviving term is nonzero

**Theorem 3.** At the common point $t=-L$ the exact vanishing
order of $H_k$ is $k$ and its first nonzero coefficient has
sign $(-1)^k$. Consequently (6) and the vector of all $c_j$
determine one another in $2^{O(L)}\operatorname{poly}(e,L)$
time and polynomial space. Only Taylor orders through $2e$
are needed for the reverse direction.

**Proof.** All $W$'s vanish at $-L$. The derivative there is
$$
 W'_{ij}(-L)=-\binom{2L-1}{L}/(L-i+j).
$$
Indeed $C'(-L)/C'(0)=(-1)^L\binom{2L-1}{L}$ and $L$
is even. A selected group in a product contributes at least one
degree. At the first possible degree every unselected group
uses $20G_{00}$, and every selected group chooses one of its
two pairs, say at slots $i,i+2$. It supplies $J$ on those
two bits, $U$ on the other pair, and the linear form
$(f'_i-f'_{i+2})/2$.

Expand the linear forms. At every selected pair at least one
chosen column has to hit that pair, because $\sum J=0$.
There are just enough choices for one hit per selected pair,
so they are bijections within the packet. The coefficient at
column $j$ of a derivative difference is
$$
 \binom{2L-1}{L}\left(\frac1{L-i-2+j}-\frac1{L-i+j}\right),
$$
positive and strictly decreasing with $j$. At a receiving
pair $l,l+2$, the moments of $J$ with the two bits are
$-1,+1$. Combining the two column choices gives the later
coefficient minus the earlier one, strictly negative for **every**
source and receiving pair. Each bijection thus has the same
sign, and the identity bijection exists. All other factors are
positive, including the unused pair sums. Multiplication over
packets and summation over locations preserve the sign. This also
works with holes at the end of the last packet.

Starting at order zero, subtract the already recovered terms and
read the coefficient at order $2j$ to recover $c_j$. The
diagonal divisor is nonzero by the proof. Compute the packet
polynomials directly by streaming $2^{4s_P}$ words. Degrees
are at most $4e(2L-1)$ in $t$. Clearing powers of $C'(0)$,
two and the displayed binomial factors uses polynomial bit lengths.
The coefficient one-norm bound for products and the determinant
bound for rational systems give polynomial bit lengths throughout.
This proves the algorithm. $\square$


## 5. Two precise reductions

Take a nonempty signed 3-CNF on occurring variables. Use the
parsimonious first two steps of [Central truth](central-truth.md)
to make $n$ exact-one rows on $n$ bits, with three distinct
bits per row and each bit occurring three times. Here $n$ is
linear in the source length and divisible by three. Put a triangle
on each row, keeping all multiplicities. The resulting multigraph
has degree six and $e=3n$. An independent set selects at most
one bit per row, so $3|I|\le n$. At equality it selects exactly
one in every row. Thus
$$
                        c_{2n}=\#\mathrm{SAT}(\Phi).              \tag{7}
$$
The coefficient subscript refers to degree sum. The corresponding
Taylor order in (6) is $4n$ after subtracting preceding terms.

**Polynomial version.** One query for the doubly averaged polynomial
of a $72n$-site ordinary formula suffices by Theorem 3. This works
also for growing $L=2^{O(\sqrt{\log n})}$, since the conversion
cost is then below the target exponent. The input to the polynomial
oracle specifies the grouping convention, not a list of placements.
Equation (7) does not assert that the coefficient of order $4n$
alone suffices before subtraction.

**Ordinary scalar version.** Put $\rho=666/509796=37/28322$.
After dividing by $509796^e$, the weight of a selected vertex
of degree $d$ is $\rho^d$. To give an original degree-six
vertex a variable activity, attach one path by a new edge to it.
The farthest path vertex is a leaf. Approaching the original vertex,
add $k$ more path vertices, each with an optional additional
pendant leaf according to a bit. For a partially built branch keep
the two sums $X,Y$ for the current root unselected or selected,
including the promised edge to its parent in its degree but
imposing no parent constraint. Start at $(1,\rho)$. At bit
$\epsilon$ the new pair is
$$
          ((X+Y)(1+\rho)^\epsilon,\quad \rho^{2+\epsilon}X).
$$
This follows by first summing the child and the optional leaf.
The new ratio $y=Y/X$ is obtained by applying
$f_\epsilon(y)=\rho^{2+\epsilon}/((1+\rho)^\epsilon(1+y))$.
The maps are injective on $[0,\rho]$, map into it and have
disjoint ranges, as
$\rho^3/(1+\rho)<\rho^2/(1+\rho)$.
Thus $2^k$ distinct ratios occur. Summing the completed branch
contributes a common factor $X+Y$ and changes the activity of
the original vertex to $\rho^7/(1+y)$. All appended vertices
have degree at most three, and the host now has degree seven.

In batches of at most $b$ original vertices, $2\le b\le n$,
use the same branch within each batch and vary the batches
independently, with $k=\lceil\log_2(b+1)\rceil$. Divide each
ordinary answer by the scale appropriate to **its** edge count
and the product of the branch factors. This evaluates the
multivariate independence polynomial with degree at most the
batch size in its respective activity. On a batch of size $s$
take $s+1$ distinct activities. Interpolate, set all batch
variables equal and extract degree $n/3$. This is (7). One may
stream each grid point, multiplying the ordinary univariate
Lagrange basis polynomials for its coordinates and keeping the
desired coefficient. Per batch a common denominator for the
basis polynomials uses polynomially many bits. The scaled values
are evaluations of an integer polynomial on a polynomial-size
catalogue of rationals per batch, so also have a common denominator
of polynomial bit length.

This uses $2^{O(n\log(2+b)/b)}$ ordinary queries on
$O(n\log(2+b))$ sites, in polynomial space. The batching
principle parallels [Positive four](positive-four.md), now on
the exact vertex exclusion sum. For $b=\lceil(\log n)^{3/5}\rceil$
an ordinary solver at the $3/5$ exponent would give time exponent
$O(n\log\log n/(\log n)^{3/5})$ on the source formulas. This
would beat the square-root logarithm. The polynomial version
avoids this last iterated-log loss.

## 6. What is computed efficiently

A direct parameter is the number of vertices of $G$ remaining
after deleting leaves and paths. More precisely let $b$ count
vertices with at least three distinct neighbours after removing
looped vertices and merging parallel edges. Retain the **original**
degrees in the weight $X^{\deg v}$. At a looped vertex only
the unselected state is legal. Enumerate the $b$ bits and check
edges between them. All remaining components are paths, cycles
or isolated vertices. For an unselected neighbour no change is
needed. For a selected neighbour suppress the selected state
of its adjacent path vertex. Multiply the two-state path
transitions $[ij=0] X^{j\deg v}$, with the prescribed suppressions,
taking a trace on cycles. This computes all $c_j$ in polynomial
space within $2^b\operatorname{poly}(e)$ time. With (6) the
exponent is $O(b+L+\log e)$.

A stronger bound holds for bounded **original** degrees, in particular
on the source graphs in (7). Under the Boolean contraction assumption
of [Central truth, Theorem 3](central-truth.md) the time exponent is
$$
          O\left(L+\log(2+e)+
              \frac{e^{7/8}+b}{\sqrt{\log(2+e)}}\right).         \tag{8}
$$
Indeed compress all paths into their endpoint tables as above.
There are $O(b)$ incidences at the high-degree vertices, hence
$O(b)$ nonconstant factors. Use one bit on each incidence, an
equality test and unary weight per remaining vertex, and one
factor per compressed path or direct edge. Handle closed factors
separately. Greedily pack the bounded-degree factors into
$O(1+e^{1/4})$ bins of capacity $O(e^{3/4})$ incidences.
At given external bits the bin enumerates its internal bits and
multiplies polynomials. Coefficients have polynomially many bits
by direct counting. Choosing one degree and digit per bin takes
$O((1+e^{1/4})\log(2+e))$ overhead in the exponent. At fixed
digits a Boolean count needs just one more bit than the number of
shared bits. Subdivide by equalities if required. A sufficiently
large constant times $e^{7/8}+b$ covers the graph size, precision,
bin degrees and entry evaluation exponents, the latter two within
the $9/10$ power of that scale. Streaming and restoring the
degrees and digits proves (8). Hence $b=O(e/(\log e)^{1/10})$
suffices for the $3/5$ bound with $L=e^{o(1)}$.
The general case with linear $b$ includes (7).

## 7. Replay

Run with assertions enabled from the research directory.

    python -B experiments/four_passage.py
    python -B experiments/passage_placements.py

The [script](../experiments/four_passage.py) and
[record](../results/four_passage.json) cover the following checks.

* Integer layer products verify the seven-layer identities and
  rational ranks. The local polynomial (1) is checked on the
  entire Boolean cube and two other points. Both 24-site examples
  are enumerated by bit-parallel evaluation of the original clauses.
* The open averaged tensor at capacities four and eight is compared
  with (5) at three shifts each, including a full dense shift. Six
  small graphs test the ordinary closure by all chain states and
  the coefficient recovery by interpolation from (6). For up to
  two edges four evaluations are also checked against an independent
  closed selection sum. A full eight-slot packet and a padded one
  test all three-group leading coefficients against interpolation
  through degree 90. The fixed-placement counterexample uses the
  actual identity slot order.
* The independent [physical placement replay](../experiments/passage_placements.py)
  sums the original pair clauses and the ring descents directly.
  It enumerates all 128 joint placements for a full eight-slot
  packet at each of 0, 1 and 9. The [raw numerators](../results/passage_placements.json)
  have respectively 1, 8 and 16 distinct values within each shift.
  Each mean agrees with (6).
* Three small original formulas are compared to an exact cover
  search on the triangles of (7). Permutations are constructed
  through 28,080 sites. This checks the reduction by stages.
  The large SAT words are not exhaustively enumerated. Branch
  ratios are verified through eight bits. Three graphs test the
  batch recovery by independently evaluating the weighted graph
  recursion. These are mathematical and finite checks outside Lean.

The remaining question is how to aggregate adjacent exclusions
when the interaction graph itself still has linearly many
branching vertices. In particular one may now work on the single
fixed positive ratio $37/28322$ with degrees at most seven, or
on the integer counts $c_j$ of the six-regular triangle graph.
No sparsity of the selected set or loss of high digits was used
in obtaining these targets.
