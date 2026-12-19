# Summing distant chords by parity and by connected supports

The setting is the ordinary permanent in [Cube residue, (11)
and Theorem 7](cube-residue.md). We use the entire count, with
arbitrary numbers of chosen chords. Write $G$ for a connected
cubic bipartite multigraph on $k+k$ vertices. Keep parallel
edges distinct. Fix a perfect matching $M$, for example the
designated chords on a Hamiltonian cycle. Use $P(G)$ for the
ordinary permanent. The target sector of (11) is $P(G)+2^k$.

## 1. An exact global cancellation with no individual chord messages

Select a subset $x$ of edges with odd degree at **every**
vertex. Put $a(x)=\#\{v\text{ on the left}:\deg_x(v)=3\}$.
The right side has the same count, since $|x|=k+2a(x)$.
Set
$$
 F(z)=\sum_{x\text{ odd}} z^{a(x)} .
$$
Here $F(0)=P(G)$, and $F(1)=2^{k+1}$ by the dimension
of the binary cycle space. In the single-cycle case, choose
one bit for each chord, and one initial cycle bit. Given
these bits, each next cycle bit is one plus the incoming bit
plus the incident chord bit modulo two. The final bit agrees
with the initial one since every chord appears twice.
This uses the very same chord variable at both ends.

**Proposition 1.** One can compute $F(-1)$ and its first
$h-1$ Taylor coefficients at $-1$ in polynomial space
and time
$$
 \operatorname{poly}(k)\sum_{j<h}\binom{k}{j}.                     \tag{1}
$$
In particular the zero-order term alone sums all $2^{k+1}$
states in polynomial time.

**Proof.** Put $x=M+c$ over the binary field where $c$
ranges over cycles. The phase $q(c)=a(M+c)\bmod2$ is
$$
 q(c)=|c|/2+|M\cap c|\pmod2.
$$
All cycle weights are even. Its polar form is $c\cdot c'$,
by taking symmetric differences. The phase is also the sum
over left vertices of the products of any two incident bits
of $x$, since the local degree is one or three. In either
description one obtains a quadratic on $k+1$ free bits.

For the coefficient of $w^j$ in $F(-1+w)$, force all
edges incident to each member of a $j$-set on the left.
These are affine tests. Sum $(-1)^{j+q(c)}$ on this affine
space, counting each $x$ exactly $\binom{a(x)}j$ times.
Row reduction solves the tests. A cross term gives the
elimination $\sum_{u,v}(-1)^{uv+uL+vH}=2(-1)^{LH}$
for affine $L,H$ in the remaining variables. A final
affine phase sums to zero or a signed power of two. This
proves (1). $\square$

There is a direct diagnostic for this first cancellation.
Let $A$ be the $k$-square binary adjacency matrix between
the shores. The radical of the polar form has dimension
$$
              d=\operatorname{nullity}(I+AA^{\mathsf T})-1.       \tag{2}
$$
Indeed the orthogonal of the cycle space is the cut space
by incidence row reduction. A cut with left and right labels
$s,t$ is a cycle precisely when $s=At,\ t=A^{\mathsf T}s$
by odd degrees. The kernel of the cut map consists of constants
by connectivity. Each radical cycle is a cut $\delta S$.
On it $q$ is $|\delta S|/2+|S|\bmod2$, independent of the
reference matching, since a matching crosses with parity
$|S|$. If this is ever one then $F(-1)=0$ by translation.
Otherwise $|F(-1)|=2^{(k+1+d)/2}$ by the same elimination.
Odd determinant of $A$ alone does not settle this test.

## 2. Removing every state on the unmarked portion

For $B$ a subset of left vertices let $G-B$ keep all
right vertices, including isolated vertices. Let $c_B$
be its component count, and write
$r_B=k-2|B|+c_B$ for its cycle-space dimension. Then
$$
 F(1+w)=\sum_{B\subseteq L} 2^{r_B}w^{|B|},\qquad
 P(G)=\sum_{B\subseteq L}(-1)^{|B|}2^{r_B}.                        \tag{3}
$$
To prove this, complement $x$ in all edges, obtaining an
even subgraph. A left triple in $x$ is an isolated vertex
of this subgraph. Requiring triples at $B$ just deletes
those vertices, and all unmarked edges sum by binary dimension.
Count edges minus vertices plus components to obtain $r_B$.

Equivalently for a retained set $T=L\setminus B$, make each
left vertex a triple on the right and let $c(T)$ count
components of the retained triples on the $k$ right vertices.
Then $r_B=2|T|-k+c(T)$. This reduces each summand to the
number of components, including isolated right vertices. The
next step is to cancel whole families of different $T$'s.

## 3. The actual unsigned count as a single cut polynomial

Make a multigraph $J$ on the right shore. For every left
vertex insert a triangle on its three neighbours, retaining
all edges and loops. Let $b(S)$ be half the size of the
cut $\delta_J S$. Every nonconstant triangle contributes
exactly one to $b(S)$. Hence $0\le b(S)\le k$.
With $C(X)=\sum_{S\subseteq R}X^{b(S)}$ we have
$$
 F(z)=2^{-k}\sum_{S\subseteq R}
                (z+3)^{k-b(S)}(z-1)^{b(S)},\qquad
 P(G)=2^{-k}3^k C(-1/3).                                        \tag{4}
$$
Indeed $2^{c(T)}$ counts binary colourings constant on
every retained triple. For each colouring, the $b(S)$
mixed triples must be deleted, giving factor $z-1$.
A constant triple gives either $z-1$ or 4 by (3).
This proves the polynomial identity including $z=1,-3$.

**Theorem 2.** Suppose $b(S)\ge\delta|S|$ whenever
$|S|\le k/2$, with $0<\delta\le1$. Then one can compute
the exact coefficients of $C$ through degree $h$, and
$F$ at $z=1$ through Taylor order $h$, in polynomial
space and time $2^{O(h/\delta)}\operatorname{poly}(k)$.

**Proof.** If $h/\delta\ge k/2$ enumerate directly. Otherwise
exactly one colour is in strict minority on each contributing
colouring and the minority has at most $D=\lfloor h/\delta\rfloor$
vertices. Count the small sets twice. For $U\subseteq R$
use $Z_U(Y,X)=\sum_{S\subseteq U}Y^{|S|}X^{b(S)}$.
Take the formal logarithm in $Y$ through order $D$.
On disconnected $U$ this logarithm is additive across
components of $J[U]$, since no triangle sees two components.
Consequently
$$
 \log Z_R=\sum_{\substack{U\text{ connected}\\1\le|U|\le D}}
    \sum_{V\subseteq U}(-1)^{|U|-|V|}\log Z_V\pmod{Y^{D+1}} .
$$
This follows by subset inversion and cancellation of any
monomial in the log involving fewer than $|U|$ vertices.
Use the canonical traversal of [Cube residue, Theorem 6](cube-residue.md)
on this new graph of degree at most six. For each connected
$j$-set the inner work costs $3^j\operatorname{poly}(k)$.
Exponentiate, sum the retained $Y$ coefficients and double
through $X$-degree $h$. Common denominators for logarithms
divide $D!$, with a further factor at most $(D!)^{D+1}$
sufficient on exponentiating. All bit lengths are polynomial.
In (4) terms with $b(S)>h$ do not affect the requested
Taylor expansion. $\square$

For example this controls the value modulo $p^h$ at a
point $z\equiv1\bmod p$ for any odd prime $p$. At $z=0$
the ratio $-1/3$ has absolute value less than one but
does not vanish in those residue rings. A truncation claim
for the integer count requires a separate argument.

## 4. An exact change of variables on the one-cycle inputs

Write the triples cyclically as $i,i+1,p_i$.
Let $s_i$ be the right bits, $a_i=s_i+s_{i+1}$ and
$d_i=s_i+s_{p_i}$ over the binary field. If
$H_{ij}=1$ exactly on the forward half-open cyclic interval
$j\in[i,p_i)$, then $d=Ha$. Every even $a$ occurs twice
and no odd $a$ occurs. Thus
$$
 C(X)=2\sum_{a:\,\mathbf1^ta=0}X^{|\operatorname{supp}a
                           \,\cup\,\operatorname{supp}Ha|}.       \tag{5}
$$
An empty interval when $p_i=i$ causes no exception.
This eliminates the extra expansion assumption for computing
through degree $h$ at cost
$O(\sum_{j\le h,\ j\text{ even}}\binom{k}{j})$ times
polynomial work. It also yields a new full-order expansion.

For each $i$, the factor at $X=-1/3$ is 1 at $00$
and $-1/3$ elsewhere. Its normalized Walsh coefficients
are **zero** at the origin and $1/3$ at each of the other
three characters. Thus summing the even input in (5) gives
$$
 P(G)=\sum_{\beta\in\mathbb F_2^k,\ t=0,1}
       \prod_i [\,(\beta_i,(H^t\beta)_i+t)\ne(0,0)\,].           \tag{6}
$$
Here and below $H^t$ denotes transpose, separate from the
bit $t$. Indeed for each choice of second character
$\beta$ the first character must equal $H^t\beta+t\mathbf1$.
Each surviving even sum contributes $2^{k-1}$, cancelling
the normalization exactly. This proof uses all degrees.

**A check on the gain.** Put $u=H^t\beta+t\mathbf1$.
Then $u_i+u_{i-1}=\beta_i+\beta_{p^{-1}(i)}$.
The nonzero condition requires $u_i=1$ whenever $\beta_i=0$.
Write the ordinary edge bits as follows:
$$
       e_i=1-\beta_i,\qquad z_i=1-u_i,\qquad y_i=1-e_i-z_i.
$$
The left sums are one, and the right sums are odd. Equal
total weight forces the right sums to be one as well. Conversely
every matching gives exactly one such pair $\beta,t$.
Thus rotating all sites simultaneously by Walsh transform
has returned to ordinary matching. The zero at the origin
does remove terms, but the surviving sum still has one term
per matching.

## 5. Mixing signs at individual sites

The same cubic triangle has a second useful decomposition.
On the two local difference bits $v$ put $q(v)=v_1+v_2+v_1v_2$
over the binary field. Its value is the indicator of a mixed
triangle. The weight 3 at zero and $-1$ elsewhere in (4)
equals $1+2(-1)^{q(v)}$. Thus for a set $T$ of triangles
let $J_T$ denote their union with multiplicity and define
$$
 Q_T(s)=|\delta_{J_T} S|/2\bmod2,\qquad
 W_T=2^{-k}\sum_{s}(-1)^{Q_T(s)},\qquad S=\operatorname{supp}s .
$$
Then
$$
                      P(G)=\sum_T 2^{|T|} W_T.                    \tag{7}
$$
This is an integer sum. There is no requirement to use a
consistent rotation on adjacent triangles. The phase uses all
shared neighbours. In fact $2^{|T|}W_T$ is already integral.

**Theorem 3.** Let $C_T$ be the even subgraphs of the
bipartite graph with left vertices $T$ and all right vertices
and all incident edges from $T$. Put $r=\dim C_T$ and
$d=\dim(C_T\cap C_T^\perp)$. The contribution of $T$ is
$$
       2^{|T|} W_T=(-1)^{|T|}
              \sum_{c\in C_T}(-1)^{|c|/2}.                      \tag{8}
$$
It is zero if a radical cycle has weight two modulo four.
Otherwise its absolute value is $2^{(r+d)/2}$.
Furthermore $W_T$ can be computed by elimination just on
the right variables. Its polar matrix is the adjacency of
$J_T$ modulo two with diagonal zero, and has rank
$2|T|-r-d$.

**Proof.** At one left vertex the local factor
$2(-1)^{q(v)}$ equals the sum of the three pair characters
$(-1)^{s_i+s_j}$ minus one. Constant triples give two,
mixed triples give minus two. On expansion, averaging each
right bit forces even incidences. An unused triple contributes
minus one and a used pair plus one. There are $|c|/2$ used
pairs. This proves (8), including parallel edges. The sign
sum and its vanishing criterion follow by polarization as
in Proposition 1.

For the rank statement the difference map to two bits per
triple has kernel the colourings constant on components,
of dimension $c(T)$. The alternating bilinear form per pair
of bits is nonsingular. One may identify each pair of bits
with an even vector of length three by
$(a,b)\mapsto(a+b,b,a)$, preserving the form as the binary
dot product. Under this map the difference vector at a triple
of colours $u,v,w$ is $(v+w,u+w,u+v)$, after choosing
the differences $u+v,u+w$. It is their orthogonal projection
to the even plane. In the direct sum of these planes the
orthogonal complement of the image is exactly $C_T$, by
the right vertex tests. Thus the rank on the image is
$2|T|-r-d$. Direct expansion of $q$ gives the stated
adjacency, with loops contributing no cross term. $\square$

## 6. Cancellation of whole support classes

Let $K(T)\subseteq T$ contain the left vertices lying on
some cycle of the induced incidence graph. All its edges
outside those cycles are irrelevant to (8). Group that
formula by $U=K(T)$. For a fixed $U=K(U)$, contract the
components of the incidence graph on $U$ to points,
keeping all right sites, even isolated ones, as members of
these points. Each remaining triple has three endpoints on
the resulting points. Call $B$ admissible if its triples,
on these contracted points, have an acyclic incidence graph.
Then (7) takes the form
$$
 P(G)=\sum_{U=K(U)}2^{|U|}W_U
        \sum_{B\text{ admissible}}(-1)^{|B|}.                    \tag{9}
$$
Indeed, adding triples preserves the cycle dimension if and
only if each added triple joins three previously different
components. This follows by counting vertices, edges and
components at each addition. It is exactly the acyclicity
test after contraction. A dimension increase produces a
cycle through some new triple, changing $K(T)$. Otherwise
(8) changes only by the sign. This proves (9).

If a remaining triple joins three different points even in
the presence of all other remaining triples that could ever
be used, toggling that triple cancels the entire inner sum.
One may first discard triples with repeated endpoints on
the contracted points. This test uses the connectivity of
the actual incidence graph, not just the sizes of the sets.

## 7. Exponentially many surviving classes on simple odd inputs

Write $p_i=i+2\bmod k$ with $k\ge 8$ not divisible by
three. This graph is simple and odd. Indeed an element of
the binary matrix kernel satisfies $x_i+x_{i+1}+x_{i+2}=0$,
so has period three, hence is constant, then zero.

Consider a cyclic binary string describing $U$ whose runs
of ones have lengths $a_1,\ldots,a_m\ge2$, with exactly two
zeros between successive runs. Each run meets a disjoint
interval of $a_j+2$ right vertices. In it each adjacent
pair of triples has two shared neighbours, making a four-cycle.
These $a_j-1$ cycles are independent by their first left
vertices and span by dimension. Every retained left vertex
lies on such a cycle. Every deleted triple has two points in
one of the retained components. Thus the inner sum of (9)
is exactly one. In the four-cycle basis the half-weight phase
is $\sum_{i=1}^{a_j-2}x_ix_{i+1}$. Adjacent cycles share
one edge, all other pairs none, and the individual phases
vanish. Its sum is $2^{\lceil(a_j-1)/2\rceil}$, by summing
the first bit to force the second bit zero, inductively.
Consequently the term in (9) is
$$
                       \prod_j(-1)^{a_j}2^{\lfloor a_j/2\rfloor}. \tag{10}
$$

On $k=10m$ with $3\nmid m$, concatenate in fixed blocks
of length ten either $1100111100$ or $1110011100$.
There are $2^m$ different surviving classes and all signs
are positive. Yet their joint contribution is exactly
$(8+4)^m$. In particular the sum of absolute values
within a single fixed support size $6m$ already exceeds
$2^m$. A bound on the number of surviving classes, even
after combining all extensions of each core and performing
its full quadratic cancellation, cannot give a sublinear
exponent on every allowed input.

More generally the entire class of strings in (10) sums in
polynomial time. Put
$$
 B(X)=\sum_{a\ge2}(-1)^a 2^{\lfloor a/2\rfloor}X^{a+2}
     =\frac{2X^4(1-X)}{1-2X^2}.
$$
Mark the first site of a run and start reading there. With
$m$ runs this gives $k[X^k]B(X)^m$ marked words. Each
unmarked word has exactly $m$ marks, even for periodic
strings. Thus the sum equals
$[X^k]XB'(X)/(1-B(X))$. This compresses those classes
without assigning an independent variable to every block.

## 8. Exact full counts with many long shifts

We give an independent way of summing all orders and all
cores for a class with unbounded chord length. This handles
both the ordinary permanent and the two-copy scalar $N$.
A chord can have either of the two orientations below.

**Theorem 4.** Assume that except for $e$ indices one can
write
$$
        p_i\equiv \epsilon_i i+\sum_{j=1}^d c_{ij} a_j\bmod k,
 \quad \epsilon_i\in\{-1,1\},\quad
        \sum_j |c_{ij}|\le B ,
$$
where the generators include 1 and $B\ge1$. Suppose the
description is given. For an integer $Q\ge2$ with
$Q^{d+1}\le k$, both full scalars can be computed in
polynomial space and time
$$
     2^{O(e+k B\log(2Q)/Q)}\operatorname{poly}(k)                 \tag{11}
$$
for polynomial-size input descriptions. The same bound
works for counts refined by any fixed number of additive
route statistics of polynomial range. If exponential
space is allowed the logarithm in (11) can be omitted.

**Proof.** For a residue $x$ let $\|x\|_k$ be its circular
distance to zero. Among the $Q^d+1$ vectors
$(j a_l\bmod k)_l$ for $0\le j\le Q^d$, two are in
the same one of $Q^d$ equal half-open boxes of side $k/Q$.
The difference $q$ of their indices satisfies
$1\le q\le k/Q$ and $\|q a_l\|_k\le k/Q$. A scan of
all $q$ finds one without storing the boxes. Place **both**
sites at index $i$ at the ordinary linear coordinate
$f(i)=\|qi\|_k$. For each good chord,
$$
 |f(p_i)-f(i)|\le \|q(p_i-\epsilon_i i)\|_k\le B k/Q.
$$
The same bound holds for the two cycle routes. Folding by
distance to zero is what permits arbitrary switches of
orientation. There is no coprimality assumption. If
$g=\gcd(q,k)$, the unfolded points occupy multiples of
$g$, each with multiplicity $g$. Every folded interval
of length $w=B k/Q$ thus contains at most $2(w+g)$
indices, with $g\le k/Q$.

Condition once on the loads of the $e$ exceptional chords,
using at most $3^e$ choices. Keep the residual demands and
include prescribed loads in the row multinomial weights.
Sort both shores by $f$ together. Every cut in this order
is crossed by $O(w)$ remaining edges, since their earlier
endpoints lie in an interval of length $w$ and degrees
are bounded. This includes cuts inside ties. A sweep with
states the loads on crossing edges now proves the space-using
bound. Alternatively split the sorted list in half, enumerate
the $O(w)$ crossing loads, and evaluate each half in turn
with those loads fixed. Stop at $O(w)$ vertices and
enumerate directly. There are $O(\log(2Q))$ levels on
a path. Streaming the recursion proves (11). No route is
duplicated or assigned different loads at its ends. All
intermediate nonnegative counts have polynomial bit length.
For additive marks use ordinary truncated polynomial arrays
after shifting negative marks, or sum shifted indices by
direct convolution. $\square$

In particular, write $l=\log_2 k$. For $B=1$ and
$d+1\le l/\log_2 l$ take $Q=\lfloor l\rfloor$.
With $e=O(k/l^{3/5})$ the exponent is $O(k/l^{3/5})$.
Thus the list of distinct signed translations can grow,
and there can be a linear number of distant chords across
a cut in the original cyclic order. For a single arbitrary
offset $p_i=i+a$, take $d=2$. In this case a sharper
choice $Q=\lfloor\sqrt{k/2}\rfloor$ is possible by
approximating $a$ alone using the indices $0,\ldots,Q$.
The generator 1 already obeys the required estimate. Then
$g\le Q$, giving exponent $O(\sqrt{k}\log k)$.
The matching graph in Section 7 is a special case.

## 9. Why the shift hypothesis needs checking on actual queries

There exist simple odd one-cycle inputs with **every** vertex
order having a cut crossed by at least $K/1100$ edges, for
arbitrarily large shore size $K$. In particular even a
description chosen after seeing the graph, including a different
Hamiltonian cycle, need not make the width estimate in Theorem 4
sublinear.

First take an alternating $2k$-cycle with uniform random
perfect matching between its shores, allowing coincidences.
With positive probability every balanced $k$-vertex set
has at least $k/100$ outgoing edges. Indeed a set failing
this has at most $k/100$ changes along the cycle, so there
are at most $2\sum_{j\le k/100}\binom{2k}j$ candidates.
For its two shore sets $A,B$ the matching contributes
$|p(A)\triangle B|$ crossings. Thus
$0.495k\le |A|\le0.505k$, and the probability for each
candidate is at most
$$
          \frac{\sum_{j\le k/100}\binom{k}j}{\binom{k}{|A|}} .
$$
For $k\ge100$ the numerator is at most $2^{0.09k}$
and the number of candidates at most $2^{1+0.10k}$.
Both follow from $\sum_{j\le m}\binom nj\le(en/m)^m$
by the binomial expansion at $m/n$, using $e<3$.
The denominator is at least $2^{0.495k}$ by symmetry
and $\binom{n}m\ge(n/m)^m$ on the smaller side.
This proves the claim.

Replace every cycle edge by the five-pair path $W$ of
[Cube residue, Section 9](cube-residue.md). The new shore
size is $K=11k$. The ordinary matching pair $(9,6)$
forces all old cycle incidences off modulo two, leaving the
unique chord matching. The new graph is simple, with a single
Hamiltonian cycle. In any order stop just after the $k$-th
original vertex. Each original crossing edge has its own
edge-disjoint path meeting this cut, proving the bound.
This is an obstruction to a small edge frontier, including
when one folds the coordinates and conditions on $o(K)$
exceptions. It leaves open simultaneous summation of frontier
assignments.

The same construction applies inside the weighted layout
step of the preceding note if one starts from a cubic
matching instance with these balanced cuts. Choose the
central vertex of each five-site path as representative.
The three old incidences have edge-disjoint routes to it
along that path. Later edge replacements preserve these
routes. Thus the width is at least $k/100$ in terms of
the **input** shore size, even with arbitrary ordering of
the paths. With the previous menu lengths this can be
$\Omega(K/\log(2+b))$. This observation concerns general
inputs to that layout step. The exact signed instances from
the earlier CNF gadgets are a further restriction.

## 10. Precision cost of the global quadratic cancellation

There is a sharp distinction between low Taylor order at
the signed point and low binary digits of the original count.

**Theorem 5.** For $0\le j\le k$ the integer
$f_j=[w^j]F(-1+w)$ satisfies
$$
 v_2(f_j)\ \ge\ \max(0,\lceil(k+1)/2\rceil-j).                   \tag{12}
$$
Use $v_2(0)=+\infty$. In particular for odd $P(G)$ the
range $j\ge\lceil(k+1)/2\rceil$ contributes an **odd**
total to $P(G)$. This holds even on the simple single-cycle
queries of [Cube residue, Theorem 8](cube-residue.md).

**Proof.** In the forced-triple sum of Proposition 1 every
triple costs at most **two** affine conditions because each
row already has odd parity. Every nonempty affine summation
domain therefore has dimension at least $k+1-2j$. A
quadratic sum on dimension $m$ is divisible by
$2^{\lceil m/2\rceil}$, proving (12). Evaluate at $w=1$
for the final statement. $\square$

There is also a term count obstruction independent of the
particular graph order. Let $x$ range over the $2^{k+1}$
odd selections and $I(x)$ be their perfect-matching
indicator. Suppose a proposed library of phases gives
a **pointwise** identity
$$
                I(x)=\sum_{\ell=1}^m a_\ell (-1)^{Q_\ell(x)}
$$
on that affine space, with $a_\ell$ rational, the phases
quadratic, and every phase having the **same polar form**.
For odd $P(G)$ it must use at least $2^{k+1}$ terms.
Multiply by the first phase. Every summand is now a
character times a constant. Every Walsh coefficient on the
left is a sum of an odd number of signed units divided by
$2^{k+1}$, hence nonzero. This proves the claim.

More generally, use a base quadratic $Q_*$ and let $r_\ell$
be the rank of the difference of the $\ell$-th polar form
from the base. The same argument gives
$$
                         \sum_\ell 2^{r_\ell}\ge 2^{k+1}.         \tag{13}
$$
Indeed the Walsh transform of a quadratic sign is supported
on exactly $2^{r_\ell}$ characters. Translation by a
radical vector forces the character on the radical, and
all extensions have equal nonzero magnitude by elimination.
In particular changing at most $h$ local quadratic phases
from a fixed background of triangle or triple phases costs
rank at most $2h$, giving $m\ge 2^{k+1-2h}$ when using
the odd-selection domain and its local triple phases.

Even for a **scalar** formula with different polar forms,
if it is a rational linear combination of unrestricted
quadratic sums over all odd states, the common denominator
must be divisible by $2^{\lceil(k+1)/2\rceil}$, by the
same divisibility proof. This rules out a short uniform
average. A large denominator by itself has only linear bit
length. Equation (13) does not apply to general scalar
identities, or to arbitrary local elimination before the
character expansion.

### The first possibly odd Taylor order is a forest count

For odd $k=2m+1$, $f_{m+1}$ modulo two equals the
parity of the spanning acyclic sets of $m$ left triples.
For even $k=2m$, the analogous formula for $f_{m+1}$
counts the acyclic sets of $m-1$ triples with exactly two
components on the right vertices. For example when $k=8$
and $p=(2,3,4,6,7,0,1,5)$, the ordinary permanent is
39 and $f_5$ is odd.

To see the count, reduce the signs in the forced-triple
formula modulo two. The complement of an odd selection
with the forced vertices deleted is an even graph. Hence
$$
 f_j\equiv\#\{T:|T|=k-j,\ C_T=0\}\pmod2 .                        \tag{14}
$$
For the even case adjoin a new isolated point as a dummy,
and introduce a variable auxiliary triple consisting of the
dummy and two distinct old vertices. For any two-component
forest, a joining pair is selected in $|U||V|$ ways
where $U,V$ are the two components. Both sizes are odd
by the vertex count in a triple tree. Thus counting with
this triple gives the same parity. We analyze both cases
by a single alternating matrix.

For an odd number $n$ of right points, for each triple
$i$ of points $a,b,c$ write
$u_i=e_a+e_b,\ v_i=e_a+e_c$ over the binary field.
Delete one fixed coordinate from each vector. Then
$$
     \operatorname{Pf}\left(\sum_i X_i(u_i v_i^t+v_i u_i^t)\right)
           =\sum_{T\text{ spanning acyclic}}\prod_{i\in T}X_i.
                                                                    \tag{15}
$$
Indeed in the pairing expansion, two or more pairs assigned
to one index give a vanishing Pfaffian of a rank-at-most-two
matrix on four or more coordinates. For distinct assigned
indices the coefficient is the determinant of the concatenated
column pairs by exterior multiplication, or equivalently by
expanding the determinant by these pairs of columns. These
columns are the incidence differences on two edges spanning
each triple, independent exactly when the expanded graph
is a tree. Replacing a triple by those two edges preserves
components and excess, proving (15).

For the even case delete the dummy coordinate, let $J_0$
be the old triangle adjacency over the binary field, and
give the added triples a common marker $X$. The sum of
their alternating matrices is $K$, with all off-diagonals
one and diagonal zero. The first potentially odd coefficient
is $[X]\operatorname{Pf}(J_0+XK)$. In particular this
coefficient is zero if $\operatorname{rank}J_0<k-2$.

In fact **every** parity in (14) can be enumerated via
principal Pfaffians with a component correction. Let $T$
be a forest of $m$ triples on $k$ points. The coefficient
it contributes to the sum of all principal Pfaffians of
order $2m$ of $J_0$ is one. Indeed each such minor
keeps $2m$ rows of the incidence differences, and is
nonsingular exactly when the deleted rows choose one point
per component. This gives the product of component sizes,
all odd. Nonforests have dependent columns in every minor.
Over the binary field the Pfaffian equals the determinant
numerically, so the entire parity polynomial is
$$
 \boxed{\qquad
   \sum_{j=0}^k (f_j\bmod2)\, X^{2(k-j)}
             =\det(I+X J_0),\qquad J_0=I+A^{\mathsf T}A .
       \qquad}                                                   \tag{16}
$$
Here the adjacency identity follows by summing the
off-diagonal pair counts, with the diagonal removed by
odd degree. With parallel edges the same identity counts
pairs with distinct endpoints modulo two. At $X=1$
the right side is $\det A$, as required. In particular
the entire parity list can be computed in polynomial time.

To see what changes over the integers, consider the lift
$\det(I+XJ)$ defined as follows.
Replace each left triple by its two integral difference
columns $u_i=e_a-e_b,\ v_i=e_a-e_c$, choosing any order
of its three neighbours. Take the skew lift
$$
                 J=\sum_i (u_i v_i^t-v_i u_i^t).
$$
For a principal set $S$ of $2m$ rows, its Pfaffian is the
sum of the signed incidence minors over $m$-sets $T$.
The determinant is its square. The diagonal of the square,
summed over principal sets, gives exactly the product of the
component sizes per forest, since every nonzero incidence
minor is a unit by leaf elimination. The off-diagonal terms
are even. This proves (16) by reduction and identifies two
specific discrepancies in the integer lift, the component
sizes and the cross terms. An additional discrepancy in
(14) over the integers is the contribution of nonforests.

## 11. All orders at once modulo powers of two

**Theorem 6.** On any connected cubic bipartite multigraph
the **entire** polynomial $F(z)$ modulo $2^h$, including
its value at zero, can be computed in polynomial space and
time $2^{O(h\log(2+k/h))}\operatorname{poly}(k)$ for
$1\le h\le k$. The correction index consists of just one
set of at most $2h-2$ original edges. For a one-cycle
input it can be restricted to the designated chords.

**Proof.** Replace each vertex by a triangle of its incident
ports as in [Split pairs](../../joint-contraction/paper/split-pairs.md). Join the two ports
of every original edge by one external edge. Assign weight
$t$ to each internal edge of a left triangle and one to
every other edge. In a perfect matching of the port graph
the external edges form an odd selection $x$, and every
odd selection has exactly one completion. The target
polynomial in these weights is
$D(t)=\sum_{x\text{ odd}}t^{k-a(x)}=t^k F(1/t)$.
Reversing its coefficient list is valid even at the endpoints.

Use any order with each triangle consecutive. Negate the
internal edge between the first and last ports of each
triangle. In the Pfaffian this removes all crossings except
between external edges, since that internal edge is used
precisely with a used middle port. The resulting sign is
$(-1)^{Q(x)}$ for a sum of products of pairs of external
bits. On the one-cycle graph order triangles along the
cycle. Put the incoming cycle port first, the chord port
second and the outgoing cycle port last. All cycle edges
then pair consecutive ports cyclically. Thus only crossings
of selected **chords** remain in $Q$.

For a set $S$ of external edges, let $p_S(t)$ be the
signed Pfaffian sum restricted to matchings containing $S$.
It is one complementary Pfaffian times the sign of putting
the pairs in $S$ first, each oriented forward in port
order. Indeed this is just the definition by signed pair
lists. For the crossing graph induced by $S$ define
$$
 m(S)=\sum_{U\subseteq S}(-1)^{|S|-|U|+Q(\mathbf1_U)}.
$$
Möbius inversion, then multiplication by the sign already
in the Pfaffian, gives the exact identity
$$
                      D(t)=\sum_S m(S)p_S(t).                    \tag{17}
$$
Moreover $m(S)$ is the sum of $(-2)^{|B|}$ over all
sets of crossing pairs on $S$ covering every element of
$S$. This follows by expanding the sign as a product of
$1-2x_ix_j$. Therefore $2^{\lceil |S|/2\rceil}\mid m(S)$.
The empty correction is one. All sets of size greater than
$2h-2$ disappear at the requested precision.

The correction weights require only binary elimination:
$$
 m(S)=(-1)^{|S|}\sum_{U\subseteq S}(-1)^{|U|+Q(\mathbf1_U)}.
$$
If $A_S$ is the binary crossing adjacency on $S$ of
rank $r_S$, this is zero when the phase is nonzero on
the radical, and otherwise has absolute value
$2^{|S|-r_S/2}$. This improves the uniform cutoff whenever
there is a rank deficit. Evaluate the complementary
Pfaffian at $t=0,\ldots,k$ by exact rational elimination,
then interpolate over the rationals **before** reducing.
Standard elimination here follows by moving a nonzero pair
to the front and taking its skew Schur complement, or
returning zero if none exists. Entries are ratios of
sub-Pfaffians by the same pair elimination, with polynomial
bit bounds from the matching expansion. All polynomial
coefficients and interpolation denominators have polynomial
bit length. Streaming the sets proves the bound. $\square$

This gives all Taylor orders at the signed point as well by
an integral binomial transform. It also makes precise why
the obstruction (13) is compatible with the algorithm. We
correct signs on the already completed port matchings and
use a separate large Pfaffian for each small correction.
We do not approximate the perfect-matching indicator by
a short sum of related quadratic phases on the whole
odd-selection space.

## 12. Removing a dense interaction before computing the digits

Here is a refinement tailored to crossings. Work on the
single-cycle input. Suppose its binary crossing matrix has
a supplied decomposition
$$
                   A_\times=R+E
$$
into alternating matrices. Let $r=\operatorname{rank}R$.
Write $L_j(E)$ for the number of $j$-sets inducing no
isolated vertices in $E$, with $L_0=1$. Then for all
orders of $F$ modulo $2^h$ a sufficient time bound in
polynomial space is
$$
 \operatorname{poly}(k)\, 2^r
                  \sum_{j\le 2h-2} L_j(E)\,2^{O(j)}.             \tag{18}
$$
The absolute constant in the $O(j)$ is independent of the
maximum degree. To prove this, expand the sign for $R$
in its $2^r$ Walsh characters using the quadratic elimination
in Section 10. Implement the characters by negating chord
edges in the port Pfaffian. For $E$, apply (17) using
its own Möbius coefficients. The rational Fourier denominator
is common to all the characters. For each fixed $S$
the resulting combined signed count is an integer, since
it just corrects the $R$ sign for every matching containing
$S$. Thus the precision cutoff still applies on $E$
alone. Alternatively accumulate these polynomial coefficients
as exact integers before reducing.

To generate supports with no isolates, recursively add an
edge bringing in at least one new endpoint. From each current
set try all edges of $E$, using only the new set and a
canonical parent rule to avoid duplicates. For a nonempty
set $S$ with no isolated vertex, choose the lexicographically
first inclusion-minimal edge cover of its induced graph
under a fixed deterministic deletion scan. Every edge of
that cover has at least one private endpoint. Delete the
first edge and take the union of endpoints of the remaining
edges as the parent. This may be empty. It again induces
no isolates and is strictly smaller. Generate each child
only when the reverse parent rule holds, and for a given
parent use only the first edge producing the same child.
Depth-first traversal has polynomial delay per visited set
including rejected tests. Thus in fact the factor $2^{O(j)}$
in (18) can be dropped, since the Möbius coefficient itself
is available by quadratic elimination.

For $E$ of maximum degree $\Delta\ge1$, a nonempty set
of size $j$ has at most $j/2$ components. Choose their
least vertices, their sizes in the order of those vertices
and canonical traversals. Hence
$$
       L_j(E)\le 2^j\sum_{c=1}^{\lfloor j/2\rfloor}
                      \binom kc \Delta^{2(j-c)}.                 \tag{19}
$$
This replaces the leading support entropy of $2h$ marked
sites by that of $h$ sites for bounded degree. For $E=0$
the full integer polynomial takes just $2^r$ Pfaffians.

**A dense family where the full sum is polynomial.**
For odd $k$ use $p_i=i+(k+1)/2\bmod k$. Each chord
joins antipodes among the $2k$ positions. Every pair
crosses. The full binary crossing matrix has rank $k-1$.
Nevertheless the phase is $\binom{|x_{\rm chord}|}{2}$
and depends only on the number of selected chords. Put
a formal variable on every chord together and evaluate
one bivariate signed Pfaffian. Negating coefficients of
chord degrees $2,3\bmod4$ restores the unsigned polynomial
exactly. The number of nonzero Möbius coefficients in (17)
is exponential here: for every even $j$ the crossing
matrix on $j$ points is nonsingular over the binary field.
The sign correction by a common variable bypasses all of them.

More generally partition the chords into $b$ classes, with
all or no crossings between each pair of classes and a
clique or independent set within each class. The sign
depends only on the class sizes selected modulo four. With
the variables specialized to fourth roots of unity, use
$4^b$ Pfaffians and the inverse discrete Fourier formula.
This uses polynomial space by streaming, including if the
inverse is computed naively at $16^b$ time. One can keep
$4^b\operatorname{poly}(k)$ time and polynomial space:
in the forward grid index write the class frequencies as
$a_j+2b_j$ and in the sign sum write the sizes as
$u_j+2v_j$, all four bits binary. Within-class clique
signs are $(-1)^{v_j}$, interclass signs are quadratic in
the $u_j$, and the Fourier factors contribute
$\mathrm i^{-a_j u_j}(-1)^{b_j u_j+a_j v_j}$.
Summing over $v$ forces $a$ to be the vector of clique
indicators. Only $2^b$ frequencies remain, and direct
summation over $u$ costs $2^b$ per frequency. All
arithmetic is exact in the Gaussian integers with powers
of two as denominators.

## 13. A free diagonal in the crossing matrix

There is a more general correction that does not require
a partition of the chords. This changes the rank parameter
itself. For a supplied binary vector $d$ put
$$
 M=A_\times+\operatorname{diag}(d),\qquad r=\operatorname{rank}M.
$$

**Theorem 7.** The entire unsigned polynomial $F$ can be
computed in $2^r\operatorname{poly}(k)$ time and polynomial
space. More precisely, for this choice of $d$ exactly
$2^r$ Walsh coefficients are nonzero in the correction
after the unary rotations below. If $A_\times$ is first
split as $R+E$ as in Section 12, the same improvement
applies to $R$ in (18).

**Proof.** Write $\mathrm i^2=-1$. For a chord selection
$x$ define
$$
 g(x)=\mathrm i^{\,\sum_j d_j x_j}(-1)^{Q(x)}.
$$
The sum in the exponent of $\mathrm i$ is integral. The
identity $a\oplus b=a+b-2ab$ gives
$$
 g(x+y)=g(x)g(y)(-1)^{x^tMy}
$$
for binary addition. On the radical $K=\ker M$, $g$
is a character taking values in $\{1,-1\}$. Extend it
by linear elimination to a character $(-1)^{s_0^tx}$.
For a frequency $s$, translation by a radical vector
forces $s\in s_0+\operatorname{im}M$ for a nonzero
normalized Walsh coefficient. Squaring the absolute value
and changing variables to the sum of the two arguments gives
$$
 |\widehat g(s)|^2=2^{-k}\sum_{v\in K}g(v)(-1)^{s^tv}.
$$
This is $2^{-r}$ on that coset. Compute $\widehat g(s_0)$
by summing once over a complement of $K$, dividing by
$2^r$. For $s=s_0+Mu$ the coefficient is
$(-1)^{s_0^tu}\widehat g(s_0)/g(u)$, by translation.
Stream $u$ over the same complement. For the Pfaffian at
frequency $s$ give each external chord the extra weight
$\mathrm i^{-d_j}(-1)^{s_j}$. The sum with these Fourier
coefficients restores exactly $g(x)\mathrm i^{-d^tx}$
on the original signed Pfaffian. This is the required
crossing correction. It preserves all powers of $t$.
Gaussian integer numerators have polynomial bit lengths
and a power of two suffices for the common denominator.
The restricted sums $p_S$ work identically, which proves
the assertion for (18). $\square$

For the uniform classes of Section 12, put a one on the
diagonal of each clique class and zero elsewhere. The
result has rank at most the number of classes. On antipodal
chords all entries become one, so only two signed evaluations
are needed. These graphs have odd permanent whenever
$3\nmid k$. Indeed on the $k$-cycle, writing $S$
for a cyclic shift and $T=S^{(k+1)/2}$, we have $T^2=S$
and the matrix is $I+T+T^2$, up to the shift convention.
The kernel argument from Section 7 applies since $T$
is a single cycle.

The optimization does have a uniform limitation on simple
odd inputs. For $p_i=i+2$ and $k\ge8$ with $3\nmid k$,
two chords cross exactly when their indices are adjacent on
the $k$-cycle. For every diagonal, a kernel vector satisfies
$x_{i+1}=x_{i-1}+d_i x_i$. It is determined by two bits,
so every completed rank is at least $k-2$. In fact the
minimum is $k-2$: choose all zeros for even $k$, or use
three ones followed by zeros for odd $k$. The zero-step
matrix squares to identity and the one-step matrix cubes to
identity. Thus even allowing arbitrary unary fourth-root
rotations in this character calculation need not compress
a prescribed order. Here Section 8 succeeds anyway.

### Finding the rotation without enumerating all diagonals

**Corollary 8.** If the minimum possible completed rank is
$\rho$, a diagonal of rank at most $3\rho$ can be found
in deterministic polynomial time. Hence the full count and
the whole polynomial are available in
$2^{3\rho}\operatorname{poly}(k)$ time and polynomial
space without a supplied completion. Finding the exact
minimum is optional and takes at most
$2^{O(\rho\log(2+\rho))}\operatorname{poly}(k)$
by the additional search below.

**Proof.** Grow two disjoint ordered index lists $I,J$
with $D=A_\times[I,J]$ nonsingular, starting empty.
Append unused distinct indices $i,j$ whenever the enlarged
submatrix is nonsingular. At termination let $s=|I|=|J|$
and $U$ be the unused indices. Every completion has rank
at least $s$. By the bordered determinant formula, on the
off-diagonal of $U$ one has
$$
         A_\times[i,j]=A_\times[i,J]D^{-1}A_\times[I,j].
$$
Set the diagonal of $U$ by the same formula. Fill the
remaining diagonal arbitrarily. The matrix on rows $I,U$
and columns $J,U$ has rank $s$ by its zero Schur
complement. Restoring the $s$ missing rows and $s$
missing columns increases rank by at most $2s$.
This proves the polynomial approximation.

For the exact algorithm let $M_0$ be this completion.
If an optimum changes $l$ diagonal entries, then
$l\le\operatorname{rank}M_0+\rho\le4\rho$.
Avoid guessing their positions. For a target rank $t$
from $s$ to $3s$, take the budget
$l_0=\operatorname{rank}M_0+t$. Search from $M_0$.
Whenever the current rank exceeds $t$, find a nonsingular
$(t+1)$-square submatrix by elimination. Some still
unchanged diagonal in its row-column intersection must
be flipped. Branch over those positions, without undoing
earlier choices on the same search path. Depth is at most
$l_0$, so depth-first search has the stated cost. The
first successful target is optimal. $\square$

### A local improvement and a lower bound on general inputs

Try in addition the diagonals zero and all ones, and keep
the best rank. This recovers the antipodal bound automatically.
On the other hand one can have both a large edge frontier
and unavoidable high completed rank for the designated cycle.
To see this, revisit Section 9 and the random permutation
before expanding the cycle edges. Orient a short initial
arc of $2\lfloor k/4\rfloor$ consecutive positions, and
let $m$ be the number of chords with their left endpoints
in the arc and their right endpoints in a disjoint arc of
the same length immediately following it. Its expectation
is $\lfloor k/4\rfloor^2/k$ and its variance is at most
the expectation by negative pairwise covariance. Thus
$m\ge k/32$ with probability tending to one.

Condition on these two endpoint sets. Their relative
permutation is uniform. Take the **first** half of the $m$
chords in left order as a red set and the rest as
blue. Then the crossing matrix on red rows and blue
columns is simply the strict order matrix at the right
endpoints. Its rank is the number of distinct nonempty
suffixes of blue after red, equivalently the number of
red-to-blue consecutive pairs in that right order. They
form a uniformly shuffled balanced two-colour string. The
probability of fewer than $m/32$ such transitions tends
to zero: the number of changes is then at most $m/16+1$,
and the corresponding strings are at most
$2\sum_{j\le m/16+1}\binom{m-1}j$, exponentially smaller
than $\binom m{\lfloor m/2\rfloor}$. This yields completed
rank at least $m/32$ for **every diagonal**, since the two
index sets are disjoint. All these properties hold at once
with positive probability by the union bound. Expanding
the cycle edges by $W$ leaves the original chords in
the same cyclic order. The resulting simple odd graph has
the all-order frontier obstruction of Section 9 and
$\rho\ge K/11264$ for its supplied chord description.
This argument does not minimize completed rank over other
Hamiltonian cycles of the expanded graph.

## 14. Reproduction and scope

Run from the research directory with Python assertions enabled.

    python -B experiments/chord_cancellation.py
    python -B experiments/folded_chords.py
    python -B experiments/chord_pfaffian.py
    python -B experiments/chord_diagonal.py

* [Cancellation record](../results/chord_cancellation.json).
  All permutations through size four and all simple layouts
  through size seven give 705 inputs and 80,090 triangle subsets.
  There are 208 simple odd layouts, of which 30 have
  $F(-1)=0$. The eight-site counterexample is separate.
  The script compares direct odd words, the cut polynomial,
  cycle-space sums, the grouped identity, the dual matching set,
  the rank formulas and (16). The field named "toggled" counts
  zero inner sums in (9), regardless of which mechanism gives zero.
* [Folded record](../results/folded_chords.json).
  Direct finite differences and a second parity count check the
  table sweep on 21 small inputs. Half-turn instances through
  1024 sites use the sweep only. The original order is the
  alternating order, not the best possible order. Eight sizes
  test the cyclic generating function from Section 7.
* [Pfaffian record](../results/chord_pfaffian.json).
  The verifier uses a memoized signed pairing recursion and
  subset Möbius transform. It tests (17) on 127 layouts at
  672 precisions, including the full polynomial separately.
* [Diagonal record](../results/chord_diagonal.json).
  The 8,410 diagonals across 131 layouts are exhaustively
  transformed using integer pairs, validating support, translations,
  inverse phases and the greedy rank bounds. Ninety layouts
  admit a rank decrease. The two structured rank calculations
  are additionally checked through 200 sites.

The experiments use extra memory for independent comparisons.
The complexity and asymptotic existence proofs are mathematical
arguments outside Lean. The input to Section 13 is the ordinary
permanent sector, which suffices through the earlier reduction.
The folded algorithm applies directly to both scalar problems.
A uniform target-exponent bound for general permutations remains
open.
