# Recovering the exact overlap of two changing cyclic words

This continues [Two tracks, Section 5](two-track-dense.md). The
local arithmetic there is unchanged. We improve the simultaneous
algorithm for the normalized switch layers. The main intermediate
result is at **full integer precision** for a restriction on track
changes. All logarithms in cost estimates are binary.

## 1. State the restriction separately from precision

There are $m$ sites, two cyclic orders $P,Q$, and two binary
words $x,y$ in their respective orders. Write $x'_i=x_{Pi}$,
$y'_i=y_{Qi}$, using successor notation. Give each site one
of constantly many types $a_i$. Its local factor is
$F_{a_i}(x_i,y_i,x'_i,y'_i)$. Entries may be integer polynomials
of polynomial degree and bit size in a fixed number of indeterminates.
Put
$$
 f_x=\#\{i:x_i\ne x'_i\},\qquad f_y=\#\{i:y_i\ne y'_i\}.
$$

**Theorem 1.** For $1\le h\le m$, the full polynomial sum of
products over $f_x,f_y\le h$ takes polynomial space with time
exponent
$$
 O\left(\log(2+m)+
 \frac{m^{7/8}+m^{2/3}h^{1/3}\log^{5/3}(2+m/h)}{\sqrt{\log(2+m)}}\right).    \tag{1}
$$
One can impose any further test on the joint histogram of the
local types and four bits computable in polynomial time. One can
also multiply by local weights that read only one track, with
arbitrary position dependence. The proof uses the Boolean
contraction bound with the same padding as
[Loop interaction, Proposition 6](../../joint-contraction/paper/loop-interaction.md).
Either direct sparse enumeration or ordinary contraction can be
used when cheaper.

**Corollary 2.** For arbitrary switch orders and input set $U$,
compute **every** $B_k(U)\bmod 2^h$ of [Two tracks,
equation (3)](two-track-dense.md) in (1). In particular the
exponent is $O(m/(\log m)^{3/5})$ through
$$
        h=O\left(\frac{m}{(\log m)^{3/10}(\log\log m)^5}\right).          \tag{2}
$$
The previous sparse enumeration gave the same exponent through
$O(m/((\log m)^{3/5}\log\log m))$. For example,
$h=\lfloor m/(\log m)^{2/5}\rfloor$ eventually lies inside
(2) and above the old sufficient range. The comparison is between
proven upper bounds.

Indeed take types inside and outside $U$, with polynomial
$W'+[i\in U]zL'$ at the actual pair of states. Use integer
representatives of both coordinates in the basis $1,\omega$
modulo $2^h$ and reduce by $\omega^2+\omega+1$. At every
site changing at least one track, both polynomial coefficients
are even in both coordinates. Thus all omitted words vanish to
the required precision, coefficientwise. We can also restrict
to fewer than $h$ sites in the union of the two change sets.
The conjugation argument of Two tracks removes the $\omega$
coordinate. Substitution in (1) proves (2), using monotonicity
of $t^{1/3}\log^{5/3}(2+1/t)$ for sufficiently small positive $t$.

## 2. A sparse estimate uniform over all the allowed words

The quantity to estimate for each type $a$ is
$$
        c_a=\sum_{i:a_i=a} x_i y_i .
$$
There is no sparsity assumption on the simultaneous ones, on
their complement, or on the distribution of types. A word is
sampled at the first position of each consecutive dyadic block
of length $D$, starting at a fixed cut on its own cycle.
Repeat the sampled bit throughout the block, calling the
result $x_D$ or $y_D$. The last block may be short. Write
$\langle v,w\rangle_a=\sum_{i:a_i=a}v_iw_i$.

Take $T$ the largest power of two at most $(m/h)^{1/3}$,
and $D_*=T^3$. Start with $\langle x_{D_*},y_{D_*}\rangle_a$.
For dyadic $D=D_*/2,\ldots,1$ add
$$
  \langle x_D-x_{2D},y_D\rangle_a+
  \langle x_{2D},y_D-y_{2D}\rangle_a.                            \tag{3}
$$
This telescopes to the exact overlap. Each difference has
squared norm at most $hD$, since only a second child of a
nonconstant parent can differ, and each such parent contains
a distinct change. For $D<T$ omit (3) in the estimate.
The total absolute error of this omission is at most $2h(T-1)$.

For each remaining scale, make a bipartite graph between the
red and blue $D$-blocks with one edge for each site of the
given type. If its biadjacency matrix is $A$, a bilinear
sum is $v^{\mathsf T}Aw$ on the two block vectors.
Use a weighted subgraph whose Laplacian approximates the
original to relative error
$\epsilon_D=1/(2\lceil\sqrt{D/T}\rceil)$. This uses
$O((m/D+1)/\epsilon_D^2)=O(m/T)$ edges per scale.
Use the same subgraph for both terms of (3). If its biadjacency
matrix is $\widetilde A$, then
$$
 |v^{\mathsf T}(\widetilde A-A)w|
 \le \epsilon_D
 \sqrt{\sum_i d_i v_i^2}\sqrt{\sum_j d'_j w_j^2}.                \tag{4}
$$
Here the degrees are in the original graph. Indeed apply the
relative Laplacian error to the sum and difference of the two
vectors supported on opposite sides, after normalizing each
to unit Laplacian energy. Zero-energy vectors contribute zero.
For the first term of (3) this error is at most
$\epsilon_D\sqrt{hDm}\le m/(2T)$, and likewise for the
second. For the initial term the bound is
$\epsilon_{D_*}m=m/(2T)$. At this coarsest scale just
paying constant relative error would lose the gain.

Round each final edge weight to the nearest multiple of
$1/(m+1)^3$, combining parallel edges first. For one type
there are at most $m$ distinct edges at each scale. The
rounding changes the estimate by at most two, since there
are at most $1+\lfloor\log m\rfloor$ scales and each
term at one edge has absolute value at most one. Take the
floor of the resulting estimate $s_a$. With
$J=1+\log_2(D_*/T)$ we may use the interval
$$
 [l_a,r_a]=[0,m_a]\cap
 [\lfloor s_a\rfloor-E,\lfloor s_a\rfloor+E],\qquad
 E=\lceil (J+2)m/T\rceil+3,                                     \tag{5}
$$
where $m_a$ counts sites of type $a$.
Thus $c_a\in[l_a,r_a]$ for **all** retained words. Both
the number of wires to compute the estimates and the total
width of these integer intervals are $O(Jm/T)$.
The estimates do not choose the input words or change their weights.

### Deterministic construction and bit costs

Here are details to make the scale-dependent version of the
[phase bins barrier construction](../../joint-contraction/paper/phase-bins.md) explicit. They
are included so that a qualitative constant-factor graph result
need not be extrapolated to varying accuracy. Work componentwise
and drop isolated vertices. Ground the Laplacian $L$ in a
component of rank $r$, with incidence columns $a_e$, and
write $v_e=L^{-1/2}a_e$, so $\sum_e v_ev_e^t=I$.
Set $\tau=\epsilon/10$. Start $A=0$ with barriers
$l=-r/\tau,u=r/\tau$. Maintain all eigenvalues between
the barriers and both inverse-distance traces at most $\tau$.
Move the lower barrier up by 1 and the upper by
$\delta=1+5\tau$, writing $Y=A-(l+1)I$ and
$Z=(u+\delta)I-A$. Both are positive definite. Let
$\Delta_l,\Delta_u$ be the positive changes in the two
potentials in absolute value due to the barrier moves alone.
Choose one edge and a reciprocal update size $q>0$ satisfying
$$
   v_e^t Z^{-2}v_e/\Delta_u+v_e^t Z^{-1}v_e
   \le q \le
   v_e^t Y^{-2}v_e/\Delta_l-v_e^t Y^{-1}v_e .                 \tag{6}
$$
Adding $v_ev_e^t/q$ preserves the invariants by the
rank-one inverse formula. In particular $q>v_e^tZ^{-1}v_e$
keeps the upper gap positive. Summed over edges, the left
endpoints are at most $1/\delta+\tau$, since
$\Delta_u\ge\delta\,\mathrm{tr}(Z^{-2})$.
The right endpoints sum to at least $1-\tau/(1-\tau)$
by $\Delta_l\le\mathrm{tr}(Y^{-2})$ and the old minimum
gap $1/\tau$. The difference exceeds $\tau$ for
$0<\tau\le1/20$. With $M'$ edge occurrences, some
interval contains a positive multiple of $\tau/(2M')$.
After $k=\lceil r/\tau^2\rceil$ steps divide by $k$.
The barriers now lie between $1-\tau$ and $1+6\tau$
in these units, proving the required accuracy and size.

The procedure uses rational arithmetic. In unnormalized
coordinates the two shifted matrices are congruences by
$L^{-1/2}$ of rational matrices. Replace an inverse by
$L^{1/2}B^{-1}L^{1/2}$ for the corresponding rational
matrix $B$, then cancel the square roots in traces and
incidence quadratic forms. The gaps are polynomially bounded
above by the barrier separation, and bounded below after
the shifts by $1/\tau-1$. Thus both potential changes
are at least an inverse polynomial, and the endpoints are
polynomially bounded since $\|v_e\|^2\le1$.
The reciprocal updates on the specified grid have logarithmic
bit length. Recompute inverses from the accumulated rational
sum using common denominators and the determinant bound.
This takes polynomial time and space. Grounding loses no
energy tests since the ungrounded forms kill constants.

## 3. Turn the estimate into an exact answer

Let $l=l_a,r=r_a,d=r-l$. For a guessed exact answer $b$
in the interval, use
$$
 [c_a=b]=\sum_{j=0}^d \binom{c_a}{j}
 \sum_{i=j}^d \binom{-l}{i-j}
     (-1)^{i-(b-l)}\binom{i}{b-l}.                            \tag{7}
$$
Terms with $i<b-l$ are taken to be zero. Indeed binomial
inversion on $0\le c_a-l\le d$ gives the delta function
in the basis $\binom{c_a-l}{i}$. Multiply the series for
$(1+z)^{c_a}$ and $(1+z)^{-l}$ to change basis.
For $l=0$ the latter series is just 1. This is an integer
identity **before** any modular reduction. The possibly dense
intersection only needs queries of size at most $d$, because
$$
        \binom{c_a}{j}=
        \sum_{|S|=j,\ S\subseteq\{i:a_i=a\}}
                 \prod_{i\in S}x_i y_i .
$$
The same marked subset must be used by the two bins. No
track must report all the sites where it is one.

Here is the rest of the bookkeeping. Guess counts of red and
blue ones separately per type. With $b$ they give the four
current-state counts by inclusion-exclusion. To get successor
information pass the **two sets** of change positions and
both bits there, allowing intersection. At a doubly reported
position charge the histogram correction only to red. Change
positions remove one copy of their current-state diagonal
entry and add their actual transition. This is a histogram
operation, so zero or singular diagonal weights cause no division.
The resulting guessed histogram determines the full polynomial
product, which is applied outside the sums. Discard guesses with
negative counts. For each word the true guess survives and
all false guesses contribute zero after (7). A test on the
histogram is therefore harmless. No such test may depend on
the auxiliary marked sets in (7).

### Cost of the joint sum

Use consecutive bins of $\lceil m^{3/4}\rceil$ on each
track and pass the actual bit at every boundary. Each selected
graph edge reads at most four sample bits, including the parent
samples. Make binary equality trees for reused samples and pack
the auxiliary vertices, including the sum contributions of the
edges, separately into bins of the same capacity. Use only
one root connection per original sample bit even across scales.
This costs $O(Jm/T)$ wires and $O(m^{1/4})$ bins, since
$J/T$ is bounded. The per-bin subtotals in the rounded units
have polynomial range, as do single-track counts, transition
histograms and their corrections. Guess all these subtotals,
check their sums, and compute (5) outside. In particular no
word is admitted based on an unjustified guess of its interval.

For each type and ordered bin pair use the list of shared sites.
Guess the three subset counts (red changes, blue changes,
marks from (7)) separately, checking the corresponding totals.
For a subset of size $s$ among $t$ common names use
$\lceil\log\binom ts\rceil$ shared bits, rejecting unused
codes. Each side enforces its exact change set, the actual
reported bits on the union, and its own ones on the marked
subset. Enforcing absence of changes at other positions is local.
Binomial concatenation over the lists therefore gives
$$
 O\left(\sqrt m+Jm/T+
  h\log(2+m/h)+(Jm/T)\log(2+T)\right)
$$
shared bits, counting even the rounding of code lengths.
Here $d\le 2E$ for each type, and $d\le m_a$.
This is $O(\sqrt m+(m/T)\log^2(2+T))$.
Each original site occurs on only a constant number of lists.
The maximum degree and local enumeration exponent are
$O(m^{3/4})$, up to logarithms. Auxiliary edge tables use
the rounded weights to check guessed subtotals locally.

There are $2^{O(\sqrt m\log(2+m))}$ choices of count guesses
and signed bin digits. All values have polynomial bit size by
the product bound and (7). In the unweighted case local entries
can still count many internal words, so include their digits.
Use the Boolean contraction of [Loop interaction, Proposition 6](../../joint-contraction/paper/loop-interaction.md)
with scale a sufficiently large constant times
$m^{7/8}+(m/T)\log^2(2+T)$ for this first choice of
accuracies. Bin degrees and query exponents
are within the $9/10$ power of this scale. At fixed digits
the number of shared bits plus one suffices as precision for
the Boolean count. Restore the weights, polynomial coefficients
and signed factors of (7) outside. One may stream the choices
for polynomial space. The argument charges all guesses, including
choices of $b,j$, and never forms a table indexed by the
pair of entire words.

**Balancing the two costs.** Edges of the estimating graphs
cost constant bits each. A site used in (7) costs an additional
logarithmic factor on average. Re-run the construction with
$a=\lceil J^{1/3}\rceil$ and accuracies $\epsilon_D/a$.
There are now $O(Ja^2m/T)$ estimator wires. In (5) use
$$
   E'=\lceil Jm/(aT)+2h(T-1)\rceil+3=O(J^{2/3}m/T).
$$
The omission and rounding bounds are unchanged. The interval
codes thus cost $O(\sqrt m+J^{5/3}m/T)$ by binomial
concatenation, since $\log(2+T)=O(J)$. The change codes
fit as well. Use scale a sufficiently large constant times
$m^{7/8}+J^{5/3}m/T$, still $O(m)$ since $J^{5/3}/T$
is bounded. All local and guessing bounds are unchanged.
Since $T\ge(m/h)^{1/3}/2$, this proves (1). $\square$

## 4. A matching power for sparse bilinear estimates

The next result concerns an estimator class. It isolates a barrier
to increasing the precision by optimizing the spectral tolerance
alone.

**Proposition 3.** Let $m=g d^2,\ h=g d$, with positive integers
$g,d$. There are orders for which any estimate
$$
      p(x)+q(y)+\sum_{\nu=1}^s w_\nu x_{i_\nu} y_{j_\nu}
$$
with absolute error at most $E$ whenever $f_x,f_y\le h$
satisfies
$$
                      s+E=\Omega(m^{2/3}h^{1/3}).               \tag{8}
$$
Weights may be arbitrary reals, the pairs need not be physical
comparisons, and both single-word functions may be arbitrary.
This includes the unrounded multiscale estimate by expanding
each difference. Rounding the final number adds at most one
unit to the error. The proof also applies with $h$ replaced
by $2gd$ and the cap imposed on the union of changes.

**Proof.** Use $g$ disjoint $d$-by-$d$ arrays. Red visits
the arrays in row order and blue in column order, concatenating
each list into a single cycle. Restrict red to be constant on
each row and blue on each column. Each word has at most $h$
changes. On these $h+h$ independent bits the overlap matrix
$A$ is block diagonal with all-ones blocks of side $d$.
Collect the estimated products in a matrix $B$ of support
at most $s$. Write $R=A-B$. Taking the mixed difference
at a pair of Boolean words and their complements eliminates
both arbitrary functions. Consequently
$$
       \max_{\xi,\eta\in\{\pm1\}^h}|\xi^t R\eta|\le 4E .
$$
With $\eta$ all ones and optimizing $\xi$ this bounds the
sum of absolute row-sum errors by $4E$. With independent
uniform signs $\eta$ and again optimizing $\xi$, it gives
$$
            4E\ge \frac{1}{\sqrt3}\sum_i\|R_{i,*}\|_2 .
$$
Indeed for a sign sum $Z$ with variance $v$, direct expansion
gives $\mathbb E Z^4\le3v^2$, and Hölder gives
$v^3\le(\mathbb E|Z|)^2\mathbb E Z^4$.

If $E\ge m/32$ or $s\ge m/64$ there is nothing to prove.
Otherwise at least half the rows have both row-sum error at
most $d/2$ and at most $4s/h$ nonzeros of $B$, by the
two sum bounds. In particular $s>0$. In each such row
$$
 \|R_{i,*}\|_2\ge \frac d2\sqrt{\frac h{4s}}-\sqrt d
                \ge \frac d8\sqrt{\frac hs}.
$$
Thus $E\ge m\sqrt{h/s}/(64\sqrt3)$. Cubing the desired
order of magnitude follows from $sE^2=\Omega(m^2h)$.
This proves (8). $\square$

The result prices individual bilinear products, even if their
locations are chosen after seeing both orders. In fact **the
example itself admits a different cheap estimate**. Multiply
the red row sum and blue column sum once per array. This is
exact on the restricted words and takes just two small integers
per array. Thus any lower bound on the cost of arbitrary
communication, or on computing a scalar after summing, would
need a different argument.

## 5. What changes for the complete count

At output precision $H$ the switch reconstruction uses
$(-64)^k B_k$. One can compute the whole contribution with
few track changes at full precision, and use Corollary 2 on
all layers that need at most $h$ digits. In adding these
results one must take disjoint parts. For example use the
full restricted sum with union size below $h$ at every
layer, then only the complementary words at
$6k+h<H$. Indeed each complementary word on layer $k$
already carries $6k+h$ powers of two in the scaled sum.
This is a divisibility assertion term by term in the transformed
ring. It does not require dropping a carry from any layer.

For the common-length queries of Two tracks, Theorem 1,
$m=\Theta(n\log\log n)$ with the specified polylogarithmic
batch and padding. The required $H=112n+1$ still exceeds
(2) asymptotically. In particular (1) does not give the
target running time on the remaining low layers of the full
integer. The lower bound (8) suggests allowing products of
**aggregates** rather than only products of two sampled bits.

## 6. How much of the wiring must a uniform estimate remember?

The square example permits a short explanation in terms of sums.
The following variant allows arbitrary nonlinear decoding, even
with unlimited computation, but charges the **description** of
the part of the estimate that depends jointly on the two words.
For this test, words are addressed by their own track positions,
with no free access to the permutation matching the two tracks.

**Theorem 4.** Let $T\ge2,\ t=T^2,\ h=tb,\ b\ge64$, and
$m=hT^3$. There is a family of two-cycle wirings such that
estimating the overlap uniformly on $f_x,f_y\le h$ within
$m/(48T)$ requires at least
$$
                \tfrac14 ht\log_2 b-1                            \tag{9}
$$
bits in the worst case for a binary description read by a fixed
decoder. The estimate may also add a wiring-dependent arbitrary
function of each track separately for free. The decoder can use
both full words, $h,b,T$ and its description. In particular
with $h\ge t^2$ and $h$ sufficiently large, this costs
$\Omega((m/T)\log h)$ bits. A list of aggregates encoded by
$O(\log m)$ bits each then needs $\Omega(m/T)$ entries
when $\log m=O(\log h)$.

**Proof.** On each side divide $h$ abstract vertices into $t$
groups of $b$ vertices. Independently for every pair of opposite
groups choose a perfect matching. Use $T$ parallel sites per
matched pair. Each vertex has $Tt=T^3$ sites. Red visits the
sites of each left vertex consecutively, blue does likewise at
right vertices. Use fixed track positions for the vertex blocks,
joining all blocks cyclically. Restrict to words constant on
these blocks, so neither word has more than $h$ changes.
The decoder sees the same input strings for the same abstract
vertex bits on every wiring. On this domain the overlap is
$T x^t A y$, now writing $x,y$ for the $h$-bit strings,
and $A$ for the simple matching-union matrix.

There are $(b!)^{t^2}\ge(b/e)^{ht}$ arrays of $ht$ choices
of matched column within its group, one entry per left vertex
and opposite group. A Hamming ball of radius $\lfloor ht/4\rfloor$
has at most $2^{ht}b^{ht/4}$ arrays even dropping the permutation
requirement. Greedy deletion leaves at least $b^{ht/4}$
wirings at pairwise distance greater than $ht/4$, since
$\sqrt b\ge 2e$. Any two corresponding matrices differ
in more than $ht/2$ entries, and in at most $2t$ per row.
Thus for $R=T(A-A')$,
$$
   \sum_i\|R_{i,*}\|_2 >
       \frac{Tht}{2\sqrt{2t}} = \frac{m}{2\sqrt2\,T}.
$$
The sign argument of Proposition 3 gives maximum signed bilinear
value greater than $m/(2\sqrt6\,T)$.
If the descriptions coincided, subtract the estimates for
these two wirings. Their joint decoders cancel, and the four
complement tests kill the remaining separate functions.
The maximum would then be at most $8m/(48T)$, strictly
smaller. Each retained wiring therefore needs a different
description. Counting binary strings through the maximum length
proves (9). $\square$

One can trade error against storage at these same sizes by
replacing $t$ by any positive divisor of both $h$ and
$m/h$ with $h/t\ge64$, and using $m/(ht)$ parallel
sites per matched pair. The proof gives the same description
bound with $b=h/t$, at tolerance $m/(48\sqrt t)$.
In particular the scale $m/T$ in (9) is not a restriction
to a single distortion parameter.

This result concerns a single synopsis that works pointwise
for all word pairs. A joint contraction may use the complete
wiring inside its local oracles at no description cost, or may
sum signed terms that do not approximate the individual words.
Those are two distinct ways to avoid the hypothesis of (9).

## 7. Reproduction and scope

Run from the research directory with the input certificates
of [Two tracks, Section 7](two-track-dense.md) present.

    python -B experiments/overlap_window.py

The [integer record](../results/overlap_window.json) includes
the script and input hashes. There are 111,265 tests of (7)
covering all $0\le l\le b,c\le r\le32$. In particular for
$[7,10]$ the weights for detecting 9 are $280,-91,22,-3$.
This polynomial is deliberately unrestricted outside the interval.

For each pair of orders through five switches, fixing the red
cycle, the program contracts the original integer matrices
$C,C-D$ directly without truncation, and checks 886 such
differences against the earlier record at its own precision.
For 166 choices of orders and sets $U$, it sums the transformed
words having at most two changes on each track at 36 bits.
It uses the elementary interval from the two marginal counts
on these small inputs, explicit subset sums in (7), and corrects
the transition histogram. Each of 64,672 histograms agrees
with the direct one, including 37,576 with simultaneous changes.
The complementary residue is obtained by subtraction from
the original matrix reference. All its layers are divisible by
16, as the first omitted cyclic change count is four. In 150
inputs including that complement changes the 36-bit scalar.
The subtraction measures the residual, not a fast way to obtain it.

The independent graph calculation uses a $512$-by-$512$
array in row and column order and five pairs of allowed words
at $h=4096$. It checks the first, unbalanced choice of tolerances.
At $D=64,32,16,8,4$ the quotient is a disjoint union of
complete bipartite graphs with $D$ vertices per side. Delete
a perfect matching in each. Its Laplacian has norm two while
the full component has positive gap $D$, by the constant
and zero-sum decomposition on each side. Thus the relative
error is at most $2/D\le\epsilon_D$. In the first case the
estimate is 53,247 and the true overlap is 54,020. This test
isolates the telescoping and spectral error calculations.
It does not run the general barrier construction, the large
Boolean contraction, or a large-scale interpolation. All the
proofs here are mathematical derivations outside the Lean project.
