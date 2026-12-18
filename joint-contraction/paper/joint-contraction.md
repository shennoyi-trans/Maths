# Joint contraction after a packet deformation

Research note, 14 December 2026. Mathematical derivations and finite tests.
This is separate from the Lean-checked width paper. Use base-two logarithms
unless indicated otherwise.

## What the old hard family counts

Let G be the number of copies of the 140-port template, counting both sides.
For the family used by CountingThetaWidth.counting, at the original point
the answer including unused declared variables is exactly

\[
       2^{91G}(7^{12}3^5)^G .
\]

Here is the argument for every permitted shuffle in that construction.
In formal/certificates/SATRootIncidence.lean, core_group puts every core
port in row group 63, outside sends its mate out of 63, and incidence makes
one endpoint a clause and the other a variable. The involution pairs
distinct ports. Every noncore owner has only one port. Therefore each core
clause has its own distinct degree-one variables. The 12 ternary and five
binary clauses give the displayed odd factor, irrespective of signs.
Every core variable is forced to one by its unary positive clause neighbours,
since RootCNF.sign is false off the core. Every remaining edge between two
singletons also has exactly one satisfying assignment. The 140G core ports
have 49G owners, and the remaining M-140G ports have M-140G owners.
CNFSize.unused thus adds 91G unused variables. This gives a polynomial-time
scalar evaluation at zero. The hard child is at a different point, T=1+2L.
The formula does not evaluate that deformed scalar.

## Exact reduction to a network on the groups

Use the recursion identity in sources/openai_quantitative_contraction.tex,
lines 384-527. At a fixed node put D=L/2^i and let P be the working
precision. A finite Newton expansion suffices. The b-th difference at zero
has a factor (2^(i+1))^b b! divided by b+1 denominators of valuation at most
i, in addition to the common numerator of valuation at least a+1.
Hence the cheap positive weight b+1 is valid, including when the common
numerator vanishes. Each tile has D/2 distinct possible degrees.

For each unordered pair e of different groups, collect both directions.
Let q_e count its tiles and w_e be the sum of the cheap weights with
multiplicity. Enumerate just the profiles w with sum less than P, including
zero. There are at most (P+1)^(r choose 2). Let N_e(w) be the exact number
of exponent lists of that weight. A zero count discards the profile.
Encode a list on B_e=ceil(log N_e) shared bits. Invalid codes give a zero
entry. Each endpoint decodes only incident lists. A vertex g returns the
child contraction for those lists, with unrelated exponents set to zero.
This is well-defined since the original formula uses just incident modes.
Each admissible global word now occurs exactly once. No group tensor is
required in tabulated form. The conversion works for arbitrary wiring.

Counting and unranking are polynomial time in the original parameters.
For the next weight j the count on a suffix obeys
\(C(h,w)=C(h+1,w)+C(h,w-j)\), omitting negative arguments and
starting with the empty suffix. The logarithms of the counts are polynomially
bounded. For any positive real x, the generating product gives
\(\ln N_e\le x w_e+2q_e/x\) by summing
\(1/[h(e^{xh}-1)]\le1/(xh^2)\). Optimizing, including w=0 separately,
and using Cauchy-Schwarz gives

\[
 B=\sum_e B_e\le {r\choose2}
   +\frac{2\sqrt2}{\ln 2}\sqrt{P\sum_e q_e}
 \le {r\choose2}+\frac{2\sqrt{12}}{\ln 2}\sqrt{PM/D}.
\]

For P=O(MD/u) the second term is O(M/sqrt(u)). If there are at most
3M/r padded endpoints per side per group, each incident tile has D/2
padded columns. The target also has D/2 corresponding padded rows.
Thus sum of incident q_e at g is at most 12M/(rD). Its degree in bits
is O(r+M/sqrt(ru)) even if all weight is concentrated around g.
Subdividing shared bits by Eq2 gives a bipartite network with 2B edges.

### Eliminating inherited precision at the second call

At counting precision write each group scalar in the integral power basis
of the extension ring modulo 2^P. Enumerate one basis coordinate and one
binary digit per group, in at most (eP)^r choices where e is the extension
degree. For a fixed choice the resulting network has Boolean predicates
as tensors. Its unsigned integer sum is at most 2^B, so residue modulo
2^(B+1) suffices. Multiply by the product of the basis elements and the
appropriate power of two in the *original* ring, and add all choices.
This is exact by distributivity and needs no compatibility between lifting
and multiplication. One may instead use h-bit chunks and B+rh bits for
the integer sum since each chunk is strictly below 2^h. An extra nilpotent
coordinate is handled by also enumerating its degree per vertex.

In particular the inner kernel can work at linear precision even if
the outer P is much larger. Reading a digit still costs a full group
evaluation. An oracle evaluation for one group uses at most 6M/r Boolean
ports and the packet entry bound exp(O(L log s)), by enumerating those
ports and the affine choices. This cost multiplies the number of inner
operations, so its logarithm adds to their exponent.

### A general interface and the current limit

Suppose a second solver for the subdivided mode network costs
2^O(B/sqrt(v)) elementary steps and queries, up to polynomial factors.
The combined exponent at a root of polynomial size and precision is at most

\[
 O\left(r^2\log s+M/r+L\log s+ M/\sqrt{uv}\right).
\]

This is an implication with a specified second solver. For example, the
usual packet proof gives v proportional to log r when r grows, r^2 is
small compared with M/sqrt(u), and r dominates any fixed power of u.
To see this, pad the inner problem scale to N=ceil(C M/sqrt(u)) with
C large enough to cover 2B and B+1. Its maximum degree is O(N/sqrt(r)).
Take v=floor(log r/4096), u_d=floor(v/2^d),
a_d=2 sum_{j<=d} u_j, and leaf cutoff ceil(N/sqrt(v)).
With r=N^o(1), L_inner<=2^(4v), the packing requirement at every
active call is met since
\(64^{4a_d}\le 2^{96v}\) and
\(2^{96v}\sqrt v=o(\sqrt r)\).
The other requirement \(L_{inner}64^{2a_d}\le 2^{52v}\) is smaller
than the cutoff. Newly created packet degrees are below N/sqrt(r).
Active depths are at most (log v)/6+O(1), so each u_d grows faster than
v^(3/4). Inherited precision is at most O(N(v+1)^2 2^a_prev) and the
next D is at least 2^(a_prev+u_d). This proves the needed precision
bound as in the source. The branching exponents sum geometrically,
the leaves cost 2^O(N/sqrt(v)), and interpolation and bit arithmetic add
only O(log s log v) to the exponent. Group oracles need only be invoked
at leaves, retaining their original digit definitions.

For the source's packing condition r^(2a) L <= M, the restriction a>=u forces
u log r <= (log M)/2. Thus using v of order log r here recovers the
square-root scale. This calculation concerns an upper-bound expression.
It is not a lower bound on scalar contraction.

For example at large M=s take log r of order (log M)^b, 0<b<1,
u=floor(log M/(64 log r)), a=2u. The outer packing constraints
hold for bounded-degree input. The profile and group-query terms are
negligible. A sufficient improvement would be an inner bound with
v=(log r)^(1+delta), b*delta>=1/10. Equivalently, for b=1/2 the
target is an exponent O(N/(log r)^(3/5)) on these particular group
predicates. This is a remaining problem.

## What padding permits

Let P0 denote the distribution of the full ordered pair of labels on a
uniform real edge. Complete the empty positions of each packet according
to its unordered pairs and orientation convention. Let Q be the distribution
over all slots. If at most cM slots were used, Q dominates P0/c pointwise.
For any subset of coordinates A, swapping the two endpoint symbols just
on A preserves Q via XOR of slot addresses. Writing S_A for this swap,
we obtain

\[
 D_{KL}(S_A P_0\Vert Q)\le\log c.
\]

More strongly, if R averages P0 over all swaps, the chain rule for relative
entropy gives
\[
 H(R)-H(P_0)=D_{KL}(P_0\Vert Q)-D_{KL}(R\Vert Q)\le\log c.
\]
Indeed Q is constant along each orbit. The smallest possible invariant
dominating mass factor is
\(c_* = \sum_O |O|\max_{z\in O}P_0(z)\), by filling each orbit to its
largest entry. For the integer packet problem multiply each orbit maximum
edge count by the inverse copy factor and round up to whole packets.
Specifically an orbit with d unequal coordinates and maximum multiplicity
h needs exactly ceil(h/2^(a-d)) packets. This also yields the sharp
overhead for repeated labels: if every label repeats one symbol throughout
all a coordinates and a fraction f of edges are bichromatic, then
\(c_*\ge 1-f+2^{a-1} f\). Only two of the 2^a orientations can occur on
real bichromatic edges in each orbit. This rules out this simple way of
reusing a large group alphabet. It does not imply the full-stock bound
for correlated labels in general.

### A conditional obstruction for correlated labels

Consider a uniformly random real edge with endpoint words X,Y, and let
Z be the first endpoint after independent fair swaps. Suppose for each
i, on every prefix of positive probability,

\[
 \max_b \Pr[Y_i=b\mid X_{<i},Y_{<i}]\le C/r.
\]

Conditioning on these prefixes and all swap bits through i can only
decrease H(Z_i | Z_{<i}). On the half of choices taking Y_i the
conditional entropy is at least log(r/C). Hence
\[
 (a/2)\log(r/C)\le H(Z)\le\log(cM).
\]
The last inequality holds because all such mixed words appear among
the padded slots. More generally the same proof gives the lower bound
one half the sum over i of H(X_i | X_<i,Y_<i)+H(Y_i | X_<i,Y_<i).
Marginal balance alone does not give the displayed conditional hypothesis.
For instance take diagonal edges with X=Y a uniformly repeated constant
word and repeat each label L times. They pack perfectly at every length.

### A useful split by concentration of the weight

On any fixed set of pairs E' with fractions at most alpha of all tiles
and beta of P in profile weight, the same Cauchy-Schwarz estimate allows
explicit enumeration using at most
\[
 |E'|+O(M\sqrt{\alpha\beta/u})
\]
bits. Take u of order sqrt(log M) as above. Even without a second solver
this reaches exponent 11/20 if a profile is supported on pairs accounting
for at most (log M)^(-3/5) of all tiles. To see the power, combine
(log M)^(-1/4) with (log M)^(-3/10). The same gain holds if the
support can be split into a small tile set and a complementary set of
small total weight, each fraction at most (log M)^(-3/5). Enumerate the
profiles first and apply both bounds. The dense, spread-out profiles
are the outstanding case.

### Stronger bound with joint summation inside blocks

Write R=log M and fix log r and u of order sqrt(R) as in the example.
For a set S of unordered pairs define
\[
 A(S)=\sum_{e\in S}\sqrt{\frac{q_e}{6M/D}\frac{w_e}{P}} .
\]
This is at most one. In fact the total encoded size of S is at most
\(|S|+O(MR^{-1/4} A(S))\), by optimizing for each pair separately.

**Profile proposition.** Use the outer parameters and bounded-degree
input of the preceding example with b=1/2. Partition the groups into
blocks. Let C denote
the pairs crossing blocks and S_j the pairs internal to block j. If
\[
 A(C)\le R^{-3/10},\qquad \max_j A(S_j)\le R^{-1/20},
\]
the contribution of the profile is computable in
\(2^{O(M/R^{11/20})}\) time with polynomial space for the counting
problem. The decidable class specified below contains all such profiles
and its total contribution obeys the same time bound.

Indeed enumerate the crossing codes. Their length is O(M/R^(11/20)).
Conditional on these codes the blocks are independent scalar sums. For
each block use the digit reduction and second solver with common padded
scale N'=ceil(C' M/R^(3/10)). The inner precision is at most N' and
each group degree divided by N' is O(R^(1/20)/sqrt(r)), which still
fits the strict packing slack 2^(96v) sqrt(v) with v=floor(log r/4096).
The cost exponent inside the block is
\(O(N'/\sqrt v)=O(M/R^{11/20})\).
Crossing enumeration and block computation add their exponents.
One can search all r^r block assignments since r=M^o(1), retain a
single partition per profile, and charge the cost of all profiles
and searches as \(\exp(M^{o(1)})\). For implementation,
round every square root upward to the next multiple of 1/r^3 with integer
comparisons. Accept if some partition passes both rounded tests with
thresholds \(4\lceil R\rceil^{-3/10},4\lceil R\rceil^{-1/20}\).
Compare by taking tenth or twentieth powers. The additional rounding
cost per sum is at most 1/r. Hence all promised profiles pass for large
M and the accepted sum satisfies the bound even in the slack region.
Generate profiles and partitions depth first. All integer comparisons,
oracle stack variables and per-call interpolation data occupy polynomial
space. Sum each accepted profile once, even if many partitions pass.

In particular one block suffices for A(all)<=R^(-1/20). A split into
a set with at most R^(-1/10) of the tile budget and its complement with
at most R^(-1/10) of the weight budget gives A(all)<=2R^(-1/20).
All pairs may be active. Multiple blocks also permit large internal
weight when internal costs are distributed over the blocks.

**Why the remaining case is real at the level of codes.** Take uniform full
pair stock, so the q_e are equal on the complete graph of groups, and
take Q=sum q_e=Theta(M/D). For the node i=0, D=L, choose
h=floor(D/(8 sqrt(u))). In every tile independently choose one degree
from each pair of degrees (2j,2j+1), for 0<=j<h, with exponent one.
The total cheap weight is at most Q h(h+1), below P for large M,
and at least Q h^2. The degrees fit the tile, and even the actual
Newton weights at t=zeta=1 fit the prescribed P by
\(a+1+b+v_2(b!)\le a+1+2b\) and D/sqrt(u) much larger than a.
For the cheap-weight profile each pair has weight Theta(q_e D^2/u).
Thus A(S) is comparable to the fraction of pairs in S with constants
independent of M. If the crossing fraction tends to zero, a largest
block contains (1-o(1))r groups since the sum of squared block fractions
is bounded by the largest fraction. Its internal A stays bounded away
from zero. The partition test then fails. There are 2^(Qh) such words
and at most (P+1)^(r choose 2) profiles, so one failing profile has
Omega(M/sqrt(u)) encoded bits. This witnesses a limit of the size
estimate. The scalar may still cancel, and no nonzero-entry premise
has been used.

## Reproducible checks

Run from the research directory with Python 3.

    python -B experiments/joint_scalar.py
    python -B experiments/joint_cycle.py
    python -B experiments/joint_orbits.py
    python -B experiments/joint_profiles.py

The first script compares an eight-slot packet with Eq2 columns, signed
clauses and equality rows to a direct rational calculation in 12 cases.
The two directions are kept separate in the finite test, an allowed
refinement of the group-pair profile. It tests unranking, invalid codes,
digit products and all local degrees in the 140-port template.
The direct and joint calculations both use the same Cauchy row generator.

In the second test the two-slot packet from g to g+1 has column bits
(x_(g+1),x_g). Group g has state (x_g,left output,right output).
For each edge the two crossing variables each have exponent zero or one.
The group matrix factors as A_g B_g through eight local states. Compute
tr(product B_g A_(g+1)) cyclically. This sums all crossing exponents
before any group matrix A_g B_g is formed. The number of scalar
multiplications in these dense matrix products is 256n+512(n-1).
Direct physical sums for n<=12, complete mode sums for n<=8 and a
separate two-bit physical transfer for n>8 check the 63 examples. The
largest has 256 groups, 2^512 formal words and 196096 matrix-product
multiplications. These are local tests of the identity and a bounded
boundary algorithm. They do not instantiate the asymptotic packing
schedule. The JSON records under results/ include source hashes.

The third test takes all 65,535 nonempty subsets of ordered pairs of
two-bit binary labels. It checks minimum packet counts by generating
slots, and the entropy inequality by exponentiating to an exact integer
comparison. Repeated-label examples are also tested up to a=11.

The fourth test uses abstract group-pair data with eight groups,
Q=28 as tile denominator, unit tile counts, P=1+sum of weights,
R=2^20, a finer 1/r^6 grid and the stricter thresholds without the
factor four. Among 4140 partitions, the uniform test passes none,
two dense blocks pass one, and a single dominant pair passes 877.
This compares the shape of the criterion on toy data only.

The source of the packet recursion and taper used throughout is
[OpenAI, quantitative contraction](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
The scalar reduction, parameter accounting and profile test above are
research derivations. The scripts verify finite instances only.
