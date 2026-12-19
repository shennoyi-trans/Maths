# Exact compression and central extraction on expanding wiring

This continues [Central truth](central-truth.md). For two permutations
on sites, with each triple distinct, take the clauses
$\neg x_i\lor x_{p(i)}\lor x_{q(i)}$. Write $F(z)$ for the
satisfying count weighted by $z$ per all-true clause. The wiring
has the two directed arcs per site, counted with multiplicity as
undirected edges for expansion. All reductions below are deterministic
and use polynomial working space. There are two results.

* A test on actual open subformulas permits full polynomial evaluation
  even on an expanding family. It also handles a shared Cauchy
  deformation of the designated reads. Full-rank exceptional reads
  can remain.
* Even on a connected uniformly expanding family with linearly many
  passing subformulas, computing the middle coefficient can encode
  arbitrary signed 3-CNF counting with linear size and linearly many
  queries. In this construction important connections remain outside
  the subformulas. The number and placement of remaining connections
  matter.

## 1. Open wires

In an auxiliary pair of permutations $a,b$ on $d$ sites, cut
the unique read of 0 along $b$, replacing its argument with $t$.
Let $y=x_0$ be the exposed bit. Define $T_{yt}(z)$ by summing all
other local bits with the stated weights. Inserting this cell in
a read from a host row to a variable means that the host now reads
$y$, and the cut row now reads the former target $t$. Use $b$
in the colour of the original arc and $a$ in the other. This
splices a permutation, preserves distinctness, and composes tables by
ordinary matrix product from reader to target.

Here are explicit factorizations $T=g h^\top$, with rows and
columns ordered 0,1. Digits denote zero-based images in order.

| cell | $a$ | $b$ | $g^\top$ | $h^\top$ |
|---|---|---|---|---|
| C | 1230 | 2301 | $1,1$ | $2+z,2+3z$ |
| D | 1230564 | 2341605 | $1,1$ | $6+9z+z^2,6+11z+7z^2$ |
| E | 10325674 | 23146705 | $5+3z,5+4z$ | $2+z,2+3z$ |

For verification enumerate the at most 256 words for each $t$.
Set $l_i=1-x_i+x_{a(i)}+(b(i)=0\,?\,t:x_{b(i)})$.
Skip a word if any $l_i=0$, then add $z^{\#\{i:l_i=3\}}$ in
row $x_0$. This is a complete finite proof by enumeration with
the executable check below. At just $z=1$ even the triangle
$120,201$ works. Its table is
$$
 \begin{pmatrix}1+z&2+z\\2&1+2z\end{pmatrix}
 =
 \binom11(2,1+2z)+(z-1)\binom10(1,-1).                        \tag{1}
$$
Thus Taylor coefficients through order $j$ at one need at most
$j$ uses of the signed second term, even with the rest of the
network attached. At a general $z$ its determinant is
$(z-1)(2z+3)$.

### The full shared-row calculation

Index the cells by **target** site $j$, so the host at $i$
reads $y_{p(i)}$ and the cell at $j$ receives $x_j$. An
unmodified wire is represented by $[y_j=x_j]$. More generally
allow supplied polynomial tables, with polynomial bit size and degree.
Keep the $q$ arcs stationary. Group consecutive rows on a $q$
cycle into packets of at most $L$ rows, with their columns
$p(i)$ in the corresponding order. Unused slots are zero.
Use the common Cauchy parameter $T$ from
[Cycle pins](../../joint-contraction/paper/cycle-pins.md) only on the host reads of $y$.
Explicitly, for packet order $i_0,\ldots,i_{k-1}$,
$$
 f_{i_a}=\sum_{b<k} W_{ab}(T)y_{p(i_b)},\qquad
 W_{ab}=\frac{\prod_{r=-L,\ r\ne b-a}^{L-1}(T-r)}
                  {\prod_{r=-L,\ r\ne0}^{L-1}(-r)}.
$$
Use the affine extension $R_z(x,x',f)$ of the host weight in the
read bit alone. For $s=1-x+x'$ this equals
$(1-f)[s>0]+f(1+(z-1)[s=2])$.
The undeformed polynomial is recovered at $T=0$. This choice
of active edges is part of the input model. The cell interiors
stay Boolean and stationary throughout.

**Theorem 1.** With all but $b$ of the tables split over the
polynomial ring, the full bivariate sum costs
$2^{b+L}\operatorname{poly}(N,L)$ time and polynomial space.
Here $N$ counts the physical sites. At zero deformation the
factor $2^L$ can be omitted. In particular the $3/5$ target
holds when $b+L=O(N/(\log N)^{3/5})$.

**Proof.** For each exception expand by its two rows, using
$g_j(y)=[y=e]$, $h_j(x)=T^{(j)}_{ex}$ at choice $e$.
For each of the $2^b$ choices form a two-by-two packet matrix
$$
 \sum_{Y\in\{0,1\}^k}\left(\prod_{a<k}g_{p(i_a)}(Y_a)\right)
 \prod_{a=0}^{k-1}
 \left[h_{i_a}(x)R_z\left(x,x',\sum_{d<k}W_{ad}(T)Y_d\right)
                                                \right]_{x,x'} .       \tag{2}
$$
The ordered product identifies stationary neighbours. Multiply
the matrices around each cycle and take its trace. Multiply cycle
answers and sum the choices. Each exported bit occurs in one packet,
and all its uses there see the same value, even in powers and
mixed terms. The two split factors can occur in unrelated packets.
This proves the formula by distributivity. At zero every packet
can be split into singletons. Clearing the common denominator once
per host row costs $O(N L\log(2L))$ bits in total. Products have
polynomial degrees and coefficient lengths by the product of
coefficient one-norms, including the $2^{O(N)}$ possible assignments.
Streaming proves the claim. $\square$

For example let $q=1230$, and use $D,C,E,C$ at targets in this
order. Changing $p=2301$ to $3012$ changes the ordinary count
from **1,564,768** to **1,566,576**. All four arcs change. Even
with no exceptions the two weights paired on an arc can both
depend on its endpoints. Formula (2) retains this effect.

**Corollary 1a (exceptions after deformation).** Suppose
$L\le N^{3/4}$. Keep the Boolean contraction assumption in
[Central truth, Theorem 3](central-truth.md). Then the exponent
for the **full bivariate** answer improves to
$$
 O\left(\log(2+N)+
      (N^{7/8}+b)/\sqrt{\log(2+N)}\right).                       \tag{2a}
$$
Thus $b=O(N/(\log N)^{1/10})$ suffices. More precisely only
exceptions whose two factors land in different bins need be charged.

**Proof.** Keep packets intact. Use bins of capacity
$2\lceil N^{3/4}\rceil$ host rows. Split long cycles greedily at
packet boundaries and pack short cycles intact by next fit.
Each nonfinal piece of a long cycle has at least $N^{3/4}$ rows,
so there are $O(N^{1/4})$ bins and cut stationary bits. Send one
shared bit for each exceptional choice from the bin holding row
$p^{-1}(j)$ to the bin holding row $j$ when different.
Both ends use precisely that choice in (2). At fixed external
bits the bin enumerates at most one internal choice per row,
computes all its packet matrices, and multiplies with fixed
endpoints or takes traces on intact cycles. This costs
$2^{O(N^{3/4})}\operatorname{poly}(N)$ with polynomial space,
also when an entire packet uses every column repeatedly. Bin
degree is $O(N^{3/4})$ since each row contributes at most
one choice of each kind. Clear denominators once by the number
of host rows in each bin. Choose bidegrees and signed digits
of the bin entry as in Central truth. This costs
$O(N^{1/4}\log(2+N))$ exponent overhead. At fixed guesses the
Boolean count uses at most the number of external bits plus
one bit of precision. At scale a sufficiently large constant
times $N^{7/8}+b$, degree and entry exponent fit its $9/10$
power. The Boolean contraction bound gives (2a). Restore the
sign, integer digit weights and common denominator afterwards.
This proof also handles site-dependent split factors. $\square$

The signed part of (1) can likewise be inserted by summing over
at most $j$ marked triangles at cost
$\sum_{i\le j}\binom{a}{i}$ times the theorem's bound for $a$
triangles. For an arbitrary mixture of undeformed full-rank reads
one may also retain their actual arcs in the reduced network.
At $T=0$, remove each split arc and absorb its two unary factors
by summing its fresh $y$ at the reader and weighting its target.
If the residual wiring admits bins of size $O(N^{3/4})$ with
$B$ crossing reads, the digit argument of
[Central truth, Theorem 3](central-truth.md) gives exponent
$O(\log(2+N)+(N^{7/8}+B)/\sqrt{\log(2+N)})$ with the same
Boolean contraction assumption. Pack bins by next fit first.
The direct bound (2) above needs no such assumption.

## 2. Expansion before summation

For clarity we use the Margulis graph on the $s\times s$ grid
modulo $s$, with outgoing maps
$(x+2y+j,y),(x,y+2x+j)$ for $j=0,1$, and the reverse edges.
The spectral estimate $5\sqrt2$ for the nonconstant eigenvalues
is [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69).
In particular a set of at most half the points has at least
$(8-5\sqrt2)/2$ edges leaving it per point, by applying
$8I-A$ to its centred indicator. Loops use both incidences.

We use the following elementary transfer. Replace each point by
a connected set of at most $C_0$ vertices. Retain a separate edge
for every crossing grid edge, and allow extra edges. For either
side of a cut let $d$ be the smaller side size, $r$ the number
of split sets and $v$ the smaller number of entire sets on one
side. Then $d\le C_0(v+r)$. At least $r$ edges cross, and at
least $\epsilon v-8r$ cross by grid expansion $\epsilon$.
Hence $d\le C_0(1+9/\epsilon)|\partial|$. Bounded connected
replacements can be iterated, also using the appropriate degree
in place of eight. Contracting disjoint matched pairs preserves
a positive expansion bound by taking preimages of cuts.

For an easy expanding family in Theorem 1 give each grid point
four sites, indexed by outgoing map $a=0,1,2,3$. Use the
four-cycle for $q$, and direct $p$ to slot $a+2\bmod4$
at the image under map $a$. Thus $p$ is bijective and the
three sites are distinct even for a grid loop. Insert C, D or E
on every $p$ arc. Each inserted cell is connected after opening
and can join its reader's set, of size now at most 36.
This proves uniform expansion of the physical wiring while the
whole distribution is computable in polynomial time at $T=0$.


## 3. A central query on a genuinely expanding instance

**Theorem 2.** The integer count of a nonempty signed 3-CNF with
$m$ clauses on occurring variables reduces to $h+1=O(m)$
queries on connected uniformly expanding wirings of one common
size $N=O(m)$. Each query asks only for $[z^{N/6}]F$.
Each queried wiring contains $\Omega(N)$ disjoint copies of C
on its wires. The algorithm is deterministic polynomial time apart
from the queries.

### Building and protecting the base

Use Steps 1 and 2 of [Central truth](central-truth.md), with the
following changes. Repeat one exact-one row if necessary so their
number $L_0$ is even. This preserves unique extension. Set
$s=\lceil\sqrt{3L_0/4}\rceil,\ R=4s^2$.
For each of the $3L_0$ occurrences of a symbol $u$ append
one new exact-one row
$(u,w_j,z_j)$, with new private $w_j$ and forced zero $z_j$.
Continue cyclically to $R$ appended rows. The value of $w_j$
is determined. Here $z_j$ is a Boolean symbol, distinct from the
weight indeterminate.

Repeat all rows three times on fresh names as before. Write
$(a,d,c)$ for one occurrence's three names in the following
order. In position $b=0,1,2$ use respectively the row copies
$b+2,b+1,b$ modulo three. The first partition puts a cell on
$(a,d,c)$ for each occurrence, of type ZERO if forced zero,
COPY otherwise. In the second partition, except for the $z_j$,
use COPY on $(a_i,d_i,c_{i+1})$ for a cyclic list of occurrences
of the symbol. Alternate each old occurrence with its own appended
occurrence, then list any extras. This preserves the equality
proof and places each old occurrence next to an appended one.

For the $z_j$ build a bipartite cubic graph on $R+R$ nodes.
At each grid point let its four left and four right nodes be
$L_a,R_a$, $0\le a<4$. Join $L_a$ to $R_a,R_{a-1}$
locally (indices modulo four), and to $R_a$ at its grid image
under map $a$. The three edge classes are perfect matchings.
Put the first ZERO cells on the left, and use further ZERO cells
on the right for the second partition. The three classes carry
the names $a,d,c$, respectively, in that order at both ends.
Even coincident endpoints pose no problem since the names are
distinct. Both partitions force all these names to zero, with
unique private completions. Every variable now occurs three times.
There are $n=39(L_0+R)$ rows and as many variables.

Choose the matching that specifies the negated variable explicitly.
Each repeated row copy $t$ owns the name in position $t$, of
type $c$. The first cell owns its $d$ port and the second its
$a$ port, in the row that uses it. Match the remaining five
rows in each cell to the five private variables. The private
indices in row order skipping the owned port row are as follows.

| cell | owns $d$ | owns $a$ |
|---|---|---|
| COPY | 02314 | 12034 |
| ZERO | 12430 | 02134 |

The two remaining edge colours follow by alternating on every
residual cycle. Define $p,q$ by these colours. The name $a$
of each appended $z_j$ appears as a **positive read** in its
repeated host row, since the row owns a $c$. These are our
protected reads.

The incidence graph expands. The two ZERO cells at the ends of
each backbone edge share its name vertex. Group both shores'
cells of a grid point and all names on its outgoing edges at
that point. These sets are connected via the local eight-cycle,
and contain a crossing edge for every crossing grid edge.
Every other vertex has bounded distance to such a set. Indeed
the private incidence graph in each cell is connected, as is
seen from its six rows. Every appended copy meets its zero name.
All names of an old occurrence are joined through its first
cell, and its second cell meets a name in an appended copy.
Every remaining cell meets such names. Attach the remaining
vertices to sets by simultaneous breadth first search, keeping
the initial sets fixed. Bounded degree and bounded distance give
a uniform size bound, so Section 2 applies. Contract the ownership
matching to get the wiring. All cells used below on a wire are
connected with the cut read removed (for A and B the three
two-cycles of the first permutation are linked by the second).
Attaching bounded chains to their reader therefore preserves
uniform expansion.

### Saturation with open reads

Take $k=R-((n/2)\bmod 2)$ distinct protected reads and put one
C on each. Write $H$ for this host polynomial including the C's.
The factor at a replaced read is $h(t)$ from C, independent of
$y$. Crucially,
$$
 \deg H\le n/3+k,\qquad
 [z^{n/3+k}]H=3^k\#\mathrm{SAT}.                                \tag{3}
$$
For a fixed host assignment and exposed reader bits let $j$
be the all-true host count. Write $F_0$ for the false host
variables, $U$ for the all-true host rows, and $v$ for the
number with two true literals. For a satisfying host,
$$
  3j=n+\sum_{\rm replaced}(y-t)-D,\qquad D=|F_0\setminus U|+v .
$$
This is the true incidence count with changed reads. Each row
contributes nonnegative slack $[i\in F_0\setminus U]+[l_i=2]$.
Zero slack is equivalent to exactly one false variable among
the three underlying bits actually used in the row. Thus any
ZERO cell with a nonzero false-bit port costs at least one unit.
If $e$ of the protected targets have $t=0$, their first
cells are distinct and their second cells are distinct because
the selected ports use one matching class. None of those rows
has a changed input. Hence $D\ge2e$, whereas the gain is at
most $e$. Equality at $j=n/3$ requires $e=0$, all $y=t=1$
and zero slack everywhere. Conversely each original solution has
one such host extension. The coefficient of $z$ in $h(1)$
is three, proving (3). This argument covers simultaneous faults
and unsatisfiable inputs.

### Cancellation without enumerating the locations

Use A and B of Central truth **opened** along the second
permutation. Direct application of the Section 1 test gives
$$
 A=\begin{pmatrix}5+6z&7+6z+2z^2\\7+5z&5+12z\end{pmatrix},
 \qquad B=A-I.
$$
For $X=A,B$, $CXC=w_X C$ where
$$
 w_A=48+106z+67z^2+2z^3,\quad
 w_B=44+102z+67z^2+2z^3 .
$$
This uses the same C on both sides, so adjacent insertions can
share it. In particular $w_A-w_B=4(1+z)$.

Set $h=(n+2k)/4$, integral by construction. Distribute $h$
positions round-robin over the $k$ protected reads. On each
use the chain $C X_1 C \cdots X_l C$. The length is uniformly
bounded since $R\ge3L_0$ and $k\ge R-1$. Use A in the first
$b$ positions and B elsewhere. The *entire* polynomial equals
$H w_A^b w_B^{h-b}$, regardless of which positions are first.
The query size and index satisfy
$$
 N=n+4k+10h,\qquad N/6=n/3+k+h .
$$
Writing $Y_b$ for its middle coefficient gives
$$
 \boxed{\displaystyle
 \sum_{b=0}^h(-1)^{h-b}\binom hb Y_b
     =4^h3^k\#\mathrm{SAT}.}                                    \tag{4}
$$
Indeed the signed sum replaces the product by $4^h(1+z)^h$
and (3) leaves only its leading term. Query answers, combination
weights and final division all have polynomial bit lengths. This
proves Theorem 2. In particular no query requires disconnected
padding. A $3/5$ exponent on this restricted middle problem
would transfer with constant overhead in the exponent.

## 4. Replay and scope

Run from the research directory with assertions enabled.

    python -B experiments/expanding_truth.py
    python -B experiments/dense_caps.py
    python -B experiments/cap_raw.py

The [first record](../results/expanding_truth.json) includes direct
open-chain enumeration, closed counts through 17 sites, Taylor
checks and five compiled sources with three queried wirings sampled
per source. Each source truth table is exhausted, checking the
unique lift of every solution. Large queries are checked structurally
and by (3)–(4), without evaluating their full histograms. The
[second record](../results/dense_caps.json) compares direct
simultaneous word sums and (2) on 1,300 rational grid evaluations
covering the degree boxes of eight examples. It reconstructs and
reevaluates every coefficient table, with nine extra width-four
packet checks. Two physical eight-site histograms are checked
independently at zero deformation. A [third check](../results/cap_raw.json)
constructs the two 27-site physical formulas and tests all
$2^{28}$ words across them by bit-parallel Boolean operations,
including all ten histogram entries. Large graph expansion uses
the cited theorem and the cut proof above.

The target left by these results is to aggregate the choices of
full-rank read rows when there are linearly many and the residual
graph still expands. The binomial saving in (4) relies on
pointwise proportionality after sandwiching. The identity
$A-B=I$ alone gives no such savings at unrelated positions.
These are research proofs and finite tests outside Lean.
