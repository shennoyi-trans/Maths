# Two simultaneous copies and a bound on reusing small replacements

We use the ordinary single-ring scalar and the two matrices of
[Ternary ring, Section 3](ternary-ring.md),
\[
 F=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 L=\begin{pmatrix}-1&6\\0&-2\end{pmatrix}.
\]
A reader bit \(y\) is matched to its own site bit \(x\) by \(L(x,y)\).
It reads its two targets through \(F\). Summing \(y\) gives the
original integer table \(R\). A replacement of \(b\) reads inserts
\(k\) new physical sites. Each entry read consumes one boundary
\(F\), each target is read once, and all new readers use the ordinary
table \(R\). Its matrix \(W(y,x)\) includes the boundary read factors
but excludes the exterior \(L\)'s. The empty direct connection has
table \(F\). All congruences below concern the **unscaled** integers
or multipliers with denominators prime to three.

## 1. A minimal simultaneous copy at one digit

**Proposition 1 (computer-assisted).** With two distinct readers,
two distinct targets and a legal single cycle after insertion, the
minimum replacement size for \(W=s I_4\bmod3\), \(3\nmid s\), is
13. This includes the option of interchanging the targets.

Here is one witness. External targets are numbered 13,14 and the
exterior readers now read 1,12 respectively. The internal reader
pairs, indexed from zero, are

    (3,4) (5,6) (10,11) (0,13) (2,3) (0,1) (4,5)
    (2,14) (6,7) (11,12) (8,9) (7,8) (9,10).

The target paths are \(13,0,1\) and \(14,2,3,\ldots,12\).
Thus this example preserves **any** original cycle by subdivision.
In bit order 00,10,01,11, summing all internal bits gives
\[
\begin{pmatrix}
1201793591&-258233145&-272343069&57975795\\
1101161301&-247002475&-249599559&55456185\\
1101004053&-236579835&-249772087&53167545\\
1008809583&-226290705&-228913557&50856875
\end{pmatrix}
\equiv 2I_4\pmod3.
\]
Compared with two independent length-seven copies it saves one
site. The one-read minimum is seven. A single open path is forced,
and enumerating its permutations up to length six gives no unit
multiple of \(I_2\). The word 1254063 works at length seven.

**Exhaustion.** The lower bound through size eleven is
[Ternary ring, Proposition 6](ternary-ring.md). For sizes 12 and
13 remove the exterior target edges. Internal vertices have target
degree two except for the two distinct entries of degree one.
Each of the two external targets likewise has degree one.
Direct reads, coincident entries, and a single reader of both
external targets cannot realize equality by Proposition 6.
An internal closed component would be disconnected from the rest
of the single cycle. Hence there are two paths. In type 0 both
join a target to an entry. Order them by increasing internal size,
allowing both output orders. In type 1 one joins the targets and
the other the entries. Relabel internal vertices consecutively
along each path. An edge directly joining the two targets is
excluded by the same-reader test. For type 1 the entry path
needs at least two vertices. No other path types are possible.
We even allow the second type when a particular exterior would
disallow the resulting cyclic order.

A routing is a bijection from internal readers to these path edges.
The [enumerator](../experiments/joint_paths.cpp) assigns first
the two readers of external targets, then the entry readers, then
the remaining edges touching any of those four sites, and finally
the other edges. Every step excludes self reads. The four sites
form an independent set in the internal conflict graph by Proposition
6. All their neighbours are fixed before the final step. Reject a
missing private neighbour, a singleton residual graph, and a sole
private neighbour which cannot touch the residual graph even after
the remaining assignments. For this last test the code rejects
only if both the private reader and every residual reader are
already assigned and no such edge exists.

Let \(S\) be the subset of the four boundary sites turned off
from the all-on state. Let \(r_S\) be the independence polynomial
at \(-1\) on the remaining interior after blocking neighbours of
the on sites and removing all four boundary sites. Recursing by
deleting one vertex, with or without all its neighbours, computes
\(r_S\) by subtraction. Require \(r_\varnothing\ne0\bmod3\) and
\[
 r_S=(-1)^{|S|+p(S)}r_\varnothing\bmod3 ,
\]
where \(p(S)\) counts matched pairs with both ends off. This is
exactly the inverse \(F\) test in Proposition 6, since changing
both ends on a factor of \(F^{-2}\) changes its value from 2 to
1, whereas changing one end preserves 2 modulo three. Test all
sixteen settings and both matchings.

| size | path type | completed after pruning | pass all-on and four single changes | pass all |
|---:|---:|---:|---:|---:|
|12|0|638490|250|0|
|12|1|1490872|372|0|
|13|0|77581070|129109|56|
|13|1|167699010|219974|0|

The 56 routings have shorter path size two (32) or five (24).
All use the unexchanged path pairing in their respective canonical
orders. The counts concern labelled representatives. We make no
claim about isomorphism classes. The [integer checker](../experiments/joint_digits.py)
recomputes all 56 matrices by summing original physical rows. \(\square\)

## 2. The next digit detects coupling

Normalize every witness by dividing by \(W_{00,00}\), a unit.
Put \(E=(W/W_{00,00}-I_4)/3\bmod3\). The fifteen free entries
of \(E\) have full affine span over the ternary field, even
separately for each of the two path sizes. Consequently, for
either fixed labelled pair of paths one can choose 16 witnesses
whose normalized differences from the first, divided by three,
are a basis on the fifteen coordinates at **every** precision.
Indeed the corresponding minor is a unit. Together with the
first witness, the normalized tables span over the 3-adic
integers exactly the module
\[
      \{aI_4+3D : a\in\mathbb Z_3,\ D\in M_4(\mathbb Z_3)\}.
\]
For a desired table \(I_4+3D\), first match its top left entry
with the first witness and then solve the remaining fifteen
equations after dividing the residual by three. This uses ordinary
linear combinations of physical queries. It does not require
dividing a physical answer by a nonunit.

There is a sharper limitation for a **single** witness. Flatten
the normalized table into rows \((y_1,x_1)\) and columns
\((y_2,x_2)\), with pivot 00,00. Subtract the outer product
of the first column and row. The remaining three-by-three
block is divisible by three. After division its mod-three rank
is one for 24 witnesses, two for 31 and three for one. None
has rank zero, so no table factors across the two lines modulo
nine. Moreover no separate invertible changes on the two lines
before or after the connector can turn it into two copies
modulo nine. Their inverses would give such a factorization.
These tests include unit rescalings and arbitrary unary gauges.
The full affine span and ranks are finite exact computations.

## 3. From universal boundary identities to physical scalar queries

The next argument explains why simply averaging many short routings
has a cost at high precision. It allows the groups in the sum to
change on every query. The restriction is that the **same**
replacement rule and coefficients work for all exterior choices.

Take \(b\) sites \(X_i\) and \(b\) reader bits \(Y_i\) around the
alternating core of [Ternary ring, Theorem 3](ternary-ring.md).
Each \(Y_i\) is matched to \(X_{\rho(i)}\) by \(L\), with
\(\rho\) a fixed permutation, for example the other visit of
the vertex on the Euler tour. The \(b\) links from \(Y_i\) to
\(X_i\) are to implement nonsingular diagonal tables with
00-entry one. The other \(b\) links from \(Y_i\) to \(X_{i+1}\)
are exterior probes \(T_i\). Each probe is any of the four
five-site physical paths 02341, 03412, 12340, 14302. Their
effective \(FM\) tables modulo three, in row-major order, are
2000,1222,0002,1121. They are a basis modulo every \(3^h\)
by elimination modulo three. These are ordinary paths, and
each preserves the target cycle. Only physical queries retaining
legality are needed in this formulation.

**Model.** For every tuple of probes suppose the desired scalar
equals modulo \(3^h\) a fixed linear combination of \(Q\) full
physical scalar evaluations. Each query replaces the first \(b\)
links by disjoint groups of internal rows. A group consumes some
reader and target ports. Its incoming reader indices are disjoint
from those of other groups and partition the \(b\) indices. The
outgoing targets can be permuted. A direct connection can be
regarded as its own zero-site group. Groupings, wirings, and
coefficients can depend on the desired links, matching and
precision, but are independent of the probe choices. No bound
on the number of distinct group shapes is imposed. The
coefficients are arbitrary residues modulo \(3^h\).

By multilinearity, an identity for the four probe choices at each
position holds also for matrix-unit probes. Pinning all \(X_i=0\)
and choosing arbitrary \(Y_i=y_i\) in this way gives
\[
 (-1)^b(-6)^{|y|}\left([y=0]-\sum_{q=1}^Q c_q
                       \prod_{g\in q} f_g(y_g)\right)=0\bmod 3^h .
                                                               \tag{1}
\]
Here \(f_g\) is the actual group table with all external targets
zero. The product of the \(L\)'s is independent of \(\rho\)
on this slice. All the loss from the nonunit six is **one digit
per selected reader**, even when groups in different queries
cross arbitrarily.

For a group of \(k\) ordinary internal sites, every \(f_g(y_g)\)
is odd and of magnitude at most \(10^k\). The all-zero interior
contributes \(5^k\) and every other interior has an even row.
This holds even with direct reads. It is the only local
arithmetic needed for the following bound.

**Theorem 2 (bounded groups).** Suppose each query uses at most
\(Cb\) internal sites in total, each group has at most \(B\)
incoming reader ports, and \(h\ge\alpha b\), for constants
\(C\ge0,\ B\ge1,\ \alpha>0\). Then
\[
                             Q\ge \exp(\Omega_{C,B,\alpha}(b)).
\]
This holds in the scalar model above and hence also for a universal
identity of open boundary tables.

**Proof.** Let \(K=\lceil2CB\rceil\), \(H=10^K\),
\(d=\lfloor\log_3 H\rfloor\), \(D=(2H+1)^2\), and
\(p=\min(1/(2B),\alpha/(4(d+1)))\). Independently on each
reader choose a linear test on the two values at 0 and 1.
With probability \(1-p\) take evaluation at zero. Otherwise
draw \(a,c\) uniformly and independently from the nonzero odd
integers in \([-H,H]\), and use
\[
                        \ell(v)=c v(0)-a v(1).
\]
The active test has value \(c\) on the desired single-bit delta,
hence costs at most \(d\) digits. If \(N\) tests are active,
all pinned assignments in their expansion have \(|y|\le N\).
By (1), for \(N<h\) the unweighted expression in parentheses
vanishes modulo \(3^{h-N}\) on that subcube. Thus if
\((d+1)N<h\), the tested target is nonzero modulo \(3^{h-N}\).
By Markov the exceptional probability is at most \(1/4\).

Every query has at least \(b/B\) groups and fewer than or equal to
\(Cb/(K+1)\le b/(2B)\) groups above size \(K\). In each remaining
group choose one reader. A test on it with \(a=f_g(0)\),
\(c=f_g(e_i)\), and only zero evaluations on the other readers of
this group, kills the entire query exactly. This event has
probability at least
\[
                   p(1-p)^{B-1}/D\ge p/(2D).
\]
The events for different groups within one query are independent.
The probability that a query survives is at most
\(\exp(-bp/(4BD))\). If \(Q\exp(-bp/(4BD))<3/4\), some sample
kills all queries while the tested target survives, a contradiction.
In particular
\[
                        Q\ge(3/4)\exp(bp/(4BD)).                \tag{2}
\]
No independence between queries was used. \(\square\)

For the specific catalogue of the 56 minimal two-read replacements,
one can sample only the realized pairs \((a,c)\) for each chosen
reader index, with either reader order permitted. The support has
size at most 112. One may take \(d\) to be the maximum actual
valuation of \(c\). Even full correlations in the selection of
which pair goes where cannot remove the exponential cost in (2).

The result concerns substitution before the exterior is known,
including tests against a complete alphabet of **physical** exteriors.
For a single prescribed SAT formula its exterior probes are fixed.
Its scalar can use identities depending on them. Such identities
are outside (1). The model also leaves open a single growing
connected group. Those are precisely two ways to avoid the proof.

## 4. Sharp site cost at a given number of queries

**Corollary 3.** Fix \(\alpha>0\) and let \(h\ge\alpha b\).
For \(2\le t\le b\), suppose
\(\log Q\le A b/t\) with \(A\) fixed, where logarithms in
this section are natural. If the maximum group arity is \(B\)
and every query has at most \(Cb\) internal sites, then
\[
                         B(1+C)=\Omega_{\alpha,A}(\log t).
                                                               \tag{3}
\]
In particular for bounded arity and \(t\to\infty\), the worst
query requires \(\Omega(b\log t)\) internal sites. This holds
also when only a constant fraction of the readers in **each**
query is in groups of arity at most \(B\), with a constant
depending on that fraction.

Indeed in (2), \(D\le\exp(O(1+CB))\) and
\(p\ge c_\alpha/(B(1+C))\). Absorbing polynomial factors into
the exponential gives
\(\log(4Q/3)\ge b\exp(-O_\alpha(B(1+C)))\).
Compare with \((A+1)b/t\). For a fraction \(\delta\), count
only those groups, take \(K=\lceil 2CB/\delta\rceil\) and
retain at least \(\delta b/(2B)\) small groups. In particular,
linear size requires almost all readers in some query to be
outside any fixed arity bound as \(t\) grows.

**Theorem 4 (upper bound in the same arithmetic).** Suppose the
diagonal links are drawn from a fixed finite number of types with
unit entries in \(\mathbb Z/3^h\). This includes all the identity
and weighted equality links of the Euler construction. Uniformly
for \(2\le t\) with \(t\log(2+t)\le b\), one can attain
\[
     \log Q=O(b/t),\qquad
     \text{maximum inserted sites}=O(b\log t)
                                                               \tag{4}
\]
using only separate one-read paths, coefficients modulo \(3^h\)
and polynomial space. No additional oracle digits are needed.
In fact any fixed number of types of invertible two-by-two tables
works. The estimate is constructive with polynomial time per query
outside the oracle, polynomial in \(b,h\).

### A local interpolation lemma

Let \(D\ge1\) links need the same invertible table \(T\).
Treat the scalar as a homogeneous polynomial \(P\) of degree
\(D\) in the four entries of their common table. All other
physical links and all shared bits may be arbitrary. We claim
that \(\binom{D+3}3\) physical substitutions of length
\(O(\log(2+D))\) suffice for \(P(T)\) at precision \(h\).

Choose an entry of \(T\) which is a unit, and normalize it to one,
keeping the removed unit to power \(D\). Lift the other entries
to integers and use their residues \(a\in\{0,1,2\}^3\) modulo
three. Write \(T(z)\) for the matrix with pivot one and other
entries \(a+3z\), so the desired normalized table is \(T(z_*)\).
Every such matrix is invertible modulo three. Choose the least
positive \(p\) with \(3^p>D\). For each triple \(j\ge0\) of
total size at most \(D\), synthesize a positive path of physical
table \(V_j=FM_j\) projectively equal to \(T(j)\) modulo
\(3^{p+1}\), using [Ternary ring, Section 3.2](ternary-ring.md)
on \(F^{-1}T(j)\). A fixed letter can always be prefixed by
adjusting the requested class. This ensures a nonempty path.
The length bound is \(O(p+1)\). The word search is polynomial
in \(D\), independent of \(h\). Over the rationals with denominators
prime to three, write the **actual** table
\[
                V_j=u_j T(z_j),\qquad z_j\equiv j\bmod 3^p,
\]
where \(u_j\) is its unit pivot. Higher digits are retained in
\(z_j\), without pretending that this point equals \(j\).

Use the square evaluation matrix
\[
       E_{ji}=\prod_{a'=1}^3\binom{(z_j)_{a'}}{i_{a'}},
       \qquad |i|,|j|\le D .
\]
These entries are integral at three. For a nonnegative integer
\(x\), the coefficient of \(X^i\) in \((1+X)^x\) modulo
three depends only on \(x\bmod 3^p\) for \(i<3^p\), by
\((1+X)^{3^p}=1+X^{3^p}\) over the field. The same holds for
any \(x\) integral at three by approximating with nonnegative
integers modulo \(3^{p+v_3(i!)}\) in the falling factorial
numerator. Thus \(E\) is lower unitriangular modulo three when
ordered by increasing total size. Its inverse is integral at
three for every \(h\).

Every polynomial \(P(T(z))\) lifts to one with coefficients
integral at three and total degree at most \(D\). It has integral
coefficients in the displayed binomial basis as well, by repeated
forward differences or the recurrence
\(x\binom{x}{i}=i\binom{x}{i}+(i+1)\binom{x}{i+1}\).
Therefore evaluate at \(z_*\) by applying its row of binomial
values times \(E^{-1}\) to
\((u_j^{-D}P(V_j))_j\). Only the known interpolation weights
need arithmetic with extra digits for factorials. For example
\(h+v_3(D!)\) digits suffice for the known \(z_j\)'s before
binomial division. These are computed from short integer paths.
The values \(P(V_j)\) are needed just modulo \(3^h\). This
distinction is essential when \(h\) is much larger than \(p\).

### Grouping the queries

Within each type partition into blocks of at most
\(D=\min(b,\lceil t\log(2+t)\rceil)\) occurrences.
Use the lemma on full blocks and the actual smaller degree on
each last block. The Cartesian product costs logarithm
\(O((b/D+1)\log(2+D))=O(b/t)\) in the stated range.
For \(t\le b\) outside that range retain \(O(b/t+\log b)\).
Every query uses at most \(O(b\log(2+D))=O(b\log t)\)
inserted sites. The blocks only synchronize word choices,
while all internal paths are disjoint. They therefore use
arity one in Corollary 3. Streaming finishes the proof. \(\square\)

For fixed \(\beta>0\), \(t=(\log b)^\beta\) gives matching
\(\Theta(b\log\log b)\) maximum size in this uniform bounded-arity
model at query exponent \(O(b/(\log b)^\beta)\). This is an
overhead for representing the requested sum by other sums.
It is not a lower bound on the time to compute one of the sums.

## 5. An application to counting with a residue-only oracle

**Corollary 5.** For \(n\)-variable cubic ternary SAT in the sense of
[Ternary ring](ternary-ring.md), \(h\ge1\) and
\(2\le t,\ t\log(2+t)\le n\), the count modulo \(3^h\) reduces
to \(\exp(O(n/t))\) single-ring queries on \(O(n\log t)\) sites
each. Each query returns only its value modulo \(3^h\).
The space and per-query work apart from the oracle are polynomial
in \(n,h\).

**Proof.** For a connected input use the Euler tour of Ternary
ring, Theorem 3. There are \(4n\) visits and \(8n\) cycle links.
The desired equality links have type \(I,\operatorname{diag}(1,1/4)\)
or \(\operatorname{diag}(1,-1/4)\). All the other links are literal
tests or transposes, invertible since each is an all-ones matrix
with a single zero. Apply the upper bound of Theorem 4 to
**all** the links with their types. Every substitution is a physical
subdivision. The \(L\)'s are unchanged. Thus the two visits to a
vertex use the same value after the interpolation, by the exact
identity \(L(a,b)L(b,a)=[a=b]4^a\) at the diagonal links.
The clause sum eliminates every unsatisfied assignment. No
hypothesis of invertibility for a neutral link is needed.
For disconnected input solve connected components separately
and multiply modulo \(3^h\). Each component with \(n_i\) variables
uses query logarithm \(O((n_i/D+1)\log(2+D))\), where
\(D=\lceil t\log(2+t)\rceil\) is chosen from the total size.
The extra logarithm from summing their query counts is
\(O(\log n)=O(n/t)\) in the given range. \(\square\)

Taking \(h=\lfloor n\log_3 2\rfloor+1\) recovers the exact integer.
The oracle can still be required to work only to **input**
counting precision even when the physical formula is much larger.
Taking \(t=(\log n)^{3/5}\), an oracle with exponent
\(O(m/(\log m)^{3/5})\) for \(m\) physical sites gives exponent
\(O(n\log\log n/(\log n)^{3/5})\) for the full count as before.
More generally if the oracle takes exponent \(O(h/(\log h)^{3/5})\)
uniformly on these \(m=O(h\log\log h)\) instances at the indicated
precision, the extra double logarithm drops out. Our result does
not implement either oracle. The lower bound of Section 3 does
not apply automatically to a literal-only exterior or to a
solver evaluating a fixed scalar.

### How to move beyond bounded groups

The proof identifies a quantitative requirement for a linear-size
universal replacement. For a fixed \(\delta>0\), take
\(B=c\log t\) with \(c>0\) sufficiently small depending on
\(C,A,\alpha,\delta\). By (3), at least one query must put
more than a fraction \(1-\delta\) of the readers in groups
larger than \(B\). This is a condition on the actual joint use
of internal sites, independent of how the choices of disconnected
paths are correlated. The 13-site construction does not suffice
by repetition. A scalar method using the literal tests themselves
would also avoid the uniform-probe hypothesis.

## 6. Reproduction and scope

From the research root in PowerShell with GCC and Python available:

    g++ -O3 -std=c++17 experiments/joint_paths.cpp -o tmp/joint_paths.exe
    ./tmp/joint_paths.exe 12 13 | Set-Content -Encoding ascii results/joint_paths.jsonl
    python -B experiments/joint_digits.py
    python -B experiments/ternary_interpolate.py

* [Search record](../results/joint_paths.jsonl) contains the path counts
  and the 56 bit-mask lists. [Integer certificates](../results/joint_digits.json)
  store the exact matrices and mixed blocks, the one-line counts and
  the four probe tables. The first-column pairs in the final
  paragraph of Theorem 2 give 112 choices, with valuation counts
  71,26,13,2 for \(v_3(c)=1,2,3,4\). For example one may take
  \(p=\min(1/4,\alpha/20)\) and obtain
  \(Q\ge(3/4)\exp(bp/448)\) for partitions into these pairs by
  using all \(b/2\) groups in the test.
* [Interpolation program](../experiments/ternary_interpolate.py)
  and [record](../results/ternary_interpolate.json) verify every
  homogeneous monomial at degrees 2,3,4,6,8 modulo \(3^{32}\).
  The projective paths are selected using only two or three
  ternary digits. The degree-four check also contracts a four-visit
  cycle with crossed matching and all four probe types. All 35
  queries in this check were also evaluated directly from the
  unsigned three-variable clauses, using 192 to 288 physical
  sites (576 to 864 variables), and combined to give
  137799117633405 modulo \(3^{32}\). A signed
  three-variable example checks the interpolated blocks on all
  local bit settings and then sums all \(3^{12}=531441\)
  nonzero-matching settings, recovering five. The program uses
  distributivity to verify the combined expression. It does not
  run the 1,128,960,000 queries of its formal Cartesian expansion.
  These new proofs and finite checks are outside the Lean width project.
