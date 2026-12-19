# Complete CNF counts from one signed paired-minor layer

This note changes the observable of [Alternating minors](alternating-minors.md).
Both tracks are **linearized with state zero at both ends**, the blue
minor has no border, and the integers retain the determinant signs.
The resulting function is defined solely by two orders. We give a
linear-size polynomial-query reduction from the full counting problem,
a sparse common matrix, and an obstruction to replacing its paired
principal minors by ordinary principal minors on the sites.

## 1. Statement and integer identity

Use red order $0,\ldots,N-1$, arbitrary blue order $q$, and their
strict order matrices $R,B$, with $R_{ij}=[i<_R j]$ and likewise
for blue. For $T\subseteq [N]$ let $E_T$ be diagonal, zero on $T$
and one elsewhere. Define
$$
 C_T(x)=\det\begin{pmatrix}E_T&-xR\\B^t&E_T\end{pmatrix},\qquad
 L_{k,j}=[x^k]\sum_{|T|=j}C_T(x).
$$
The oracle in this note takes one permutation on $N=12H$ names and
returns **only** $L_{2H,H}$ over the integers.

**Theorem 1.** Let a CNF have $n$ variables, $r$ clauses and $s$
occurrences. Put
$$
 t=1+n+r+3s,\qquad m=12t+14r+42s,\qquad H=2m+6 .
$$
Its full number of solutions is deterministically recoverable in
polynomial time with at most $6(12H-m+1)^2$ calls of this one type.
Every query has $N=24m+72$ sites. The oracle answer can equivalently
be supplied modulo $2^{3N+2}$. The construction uses no primes of
growing size or group expansion hypotheses.

Consequently a polynomial-space algorithm for these sums at exponent
$O(N/(\log N)^{3/5})$ gives the same exponent for full CNF counting
in linear input size $1+n+r+s$. In particular it applies directly to
cubic formulas. The exponent transfer has no iterated logarithm loss.
This is a different oracle from the binary layer and from the physical
one-switch coefficient of [Change filter](change-filter.md).
Section 5 gives the baseline algorithm and the part with a faster bound.

To prove the theorem use the local table
$$
 U(z,w)=I+z(E_{03}+E_{30})+wE_{33}
$$
on states red plus twice blue, with matrix units here denoted by
$E_{ab}$. A single changes 00 to 11 or conversely. A double is the
marked diagonal summand at 11. For a set $S$ of singles let
$\epsilon_q(S)$ be the sign of the blue subsequence on $S$ relative
to red. Multiply every walk by this sign. Let $P_q(z,w)$ be the
resulting sum from input 00 to output 00. Write
$c_{k,e}=[z^{2k-2e}w^e]P_q$. Then
$$
       L_{k,j}=\sum_{e=j}^k\binom ej c_{k,e}.                    \tag{1}
$$

Indeed expand the determinant using its retained diagonal entries.
The remaining top and bottom sets $A,D$ have the same size $k$
and include $T$. Swapping the two blocks supplies $(-1)^k$,
cancelled by the sign in $-xR$. The contribution is
$x^k\det R[A,D]\det B[A,D]$ with both minors indexed in red order.
Sorted in its own track order, either comparison minor has columns
that are prefixes of ones. Its determinant is zero unless the lengths
are $1,\ldots,k$, when it is one. Thus the merged letters alternate
A,D starting in A on both tracks, with ties read D then A.
Sorting the blue minor contributes the product of the signs on A and
D. This is exactly the sign on the full letter sequence since each
type occupies the same parity of positions on both tracks. Every
doubled site moves its two adjacent letters as a unit, contributing
an even number of inversions with every other site. Deleting all such
pairs leaves $\epsilon_q(S)$. Each walk chooses $\binom ej$
possible $T$'s. This proves (1) over the integers including degree zero.
Each pair of sets has weight of absolute value at most one before choosing
$T$. There are at most $4^N$ pairs and $2^N$ marked subsets,
giving the asserted signed precision.

### One sparse system

Write $M$ for the matrix at empty $T$. Its determinant has constant
coefficient one. Over $\mathbb Q(x)$ put $K=I-M^{-1}$ and let
$D(T)$ select both indices per site. The determinant lemma gives
$$
       C_T(x)=\det M\ \det K[D(T),D(T)].                         \tag{2}
$$
Indeed the change to $M$ is minus the diagonal projector on the
selected coordinates. The multiplication in (2) precedes coefficient
extraction. Subtract the next original red row from each ordinary top
row except the last. Subtract the previous original blue row from each
bottom row except the first. Call the transformation $F$. Then $FM$
has at most three nonzeros per row, determinant unchanged, and
$M^{-1}=(FM)^{-1}F$. No sparsity assumption about the inverse is used.

## 2. Signed short paths at integer precision

An open path has six possible nonzero entries $(a,b,c,d,e,f)$,
the four diagonal entries followed by $00\to11,11\to00$.
This follows from conservation of red minus blue. The number of
singles on a path has parity determined by the change of the red bit.
Therefore for two whole paths that exchange order between the tracks
the exterior sign is minus one exactly when both paths use off-diagonal
entries. Internal signs can be summed **before** gluing. This observation
is important when a zero in a summed path comes from cancellation.

At $z=1,w=0$ use the following paths with red in increasing order.
The columns on the right are the exact open sums with internal signs.

| name | blue | $(a,b,c,d,e,f)$ |
|---|---|---|
| turn | 021 | $(3,0,0,3,3,3)$ |
| A | 24310 | $(3,-6,-6,3,0,0)$ |
| B | 3210 | $(1,-4,-4,1,0,0)$ |
| opposite | 045321 | $(0,-6,-6,0,0,0)$ |

These identities follow by enumerating at most 64 single subsets for
each input pair. Toggle the bits in their respective orders, rejecting
unequal inputs to any single. Multiply by the inversion sign on the
subset. The same rule with an additional factor $(1+w)^b z^{|S|}$,
where $b$ counts unflipped sites with both inputs one, verifies the
polynomial identities below.

Introduce $t$ spins, consisting of a reference fixed to zero, the
variables, the clauses, and three private spins per occurrence. Also
introduce a separate opposite for each spin. Make $2t$ intervals,
each ending at a turn, in the same order on red and blue. The reference
interval comes first. Place an interaction $W(i,j)$ on the red
interval of spin $i$ and blue interval of spin $j$, with the
listed local order. It suffices to append paths in input order to
each interval. Each turn forces equality of both incoming bits
and equality of both outgoing bits, independently. Thus each interval
has its own spin. After summing paths only turns can be off diagonal
and no two turns cross. All inter-path signs therefore disappear.
Both global inputs and outputs are 00. The first spin is fixed and
there is no additional spin after the last turn.

Write $\bar i$ for the opposite. Apply one opposite path per pair.
It forces complementarity and contributes $-6$. Write 0 for the
reference. For each clause spin $y$, place two $A(y,0)$ and
one $B(y,\bar0)$. Their product is $-36(-1)^y$.

For a literal let $x$ denote its truth bit, using the opposite for
negative literals. Use a private spin $h$ with
$A(h,x),A(h,y),B(h,0)$. For each of $i=x,y$ use its own further
private spin $p$ with $A(i,p),A(p,\bar0),B(p,\bar0)$.
The last two factors have values $24,3$ at $p=0,1$.
Summing this private spin gives $54,-135$ at $i=0,1$.
Writing $l=x+y$ in ordinary integers, all three private sums give
$$
  9\cdot54^2(-5/2)^l
   \left((-2)^l-4(-2)^{2-l}\right)
    =-135\cdot54^2 [l<2].                                       \tag{3}
$$
In particular every allowed input has the same integer weight.
For fixed variable values, $y=1$ is allowed only if the clause
is false, in which case the two choices of $y$ cancel. This also
handles empty clauses, repeated literals, unused variables, and an
empty formula. We obtain
$$
 P_q(1,0)=3^{2t}(-6)^t(-36)^r(-135\cdot54^2)^s
                     \#\mathrm{SAT}(\Phi).                      \tag{4}
$$
The turns and opposite paths cost $12t$, the clause fields cost
$14r$, and each occurrence uses $14+2\cdot14=42$ sites.

## 3. Extracting one central moment

Use $P=E_{00}$ for the boundary projector on state 00.
There are four short integer combinations of actual blue orders
with exact signed polynomial tables as follows.

| length | number of paths | summed table |
|---|---|---|
| 4 | 13 | $4z^2w^2P$ |
| 4 | 13 | $-2z^4I$ |
| 5 | 18 | $20z^4wI$ |
| 6 | 36 | $-15z^6I$ |

The [integer certificate](../results/signed_central.json) gives the
permutations and multipliers in its selectors section. To verify, apply
the subset rule of Section 2 or the independent three-choice enumeration
in [signed replay](../experiments/signed_replay.py), summing every
entry in $\mathbb Z[z,w]$. No evaluation or modular rank heuristic
is required. For padding append a new site on red and **prepend** it
on blue. Acting on $P$ this preserves $P$. The remaining possible
new flip would need the newly supplied red input 0 and blue input 1
to be equal, which is impossible. More explicitly this operation sends
$$
 (a,b,c,d,e,f)\mapsto
 (a,b-zf,c-ze,(1+w)d,e+zc,f+zb).
$$
The minus signs account for crossing a selected single over the old
path. This map is linear, even when applied to a sum of paths.

For each $0\le j\le k\le m$ take a common suffix with table, up to
a known nonzero multiplier,
$$
        z^{f}w^b P,\qquad f=2(H-k+j),\quad b=H-j .               \tag{5}
$$
Use $\lfloor b/2\rfloor$ copies of the first selector and $b\bmod2$
of the third. The remaining single degree is even and at least four,
since
$$
 f-2\lfloor b/2\rfloor-4(b\bmod2)
       \ge H-2m+3j-3\ge3.
$$
Fill it by fours and at most one six. There is at least one projector.
Before padding the length is $f+b\le3H$. Pad one projector as
above to make the suffix length $12H-m$. These paths use both tracks
in the same block order, and follow the entire original exterior on
both tracks. Thus the internal signs multiply without extra exterior
signs. The projector retains precisely its 00 to 00 response.

A double has twice the degree of a single for the half-size test.
Consequently only original half-size $k$ can contribute to the
new $L_{2H,H}$. On dividing by the known multiplier the answer is
$$
             y_{k,j}=\sum_{e=j}^k\binom{H+e-j}H c_{k,e}.
$$
Since $\sum_{l\ge0}\binom{H+l}H v^l=(1-v)^{-H-1}$, we have
$$
     \sum_{k=0}^m\sum_{j=0}^k(-1)^j\binom{H+1}j y_{k,j}
        =\sum_{k=0}^m c_{k,0}=P_q(1,0).                         \tag{6}
$$
In particular the constant term is included.

## 4. Avoiding an exponential list of calls

Do not expand products of the path lists. At each length keep a
rational basis consisting of actual permutations of that length.
Seed with all orders through length six. At each next length include
each earlier retained permutation with a final selector term appended
as a block of the right length, and include the one-site prepend on
blue and append on red. Keep an independent subset by exact elimination.
For efficiency it suffices to start at length four, include the seed
lengths explicitly, and also allow both identity-ordered extensions
where needed. Ordinary concatenation with a fixed path is linear on
the open tables, as is prepend on blue. Induction gives every required
suffix in the span. One can place the padded projector first.

At the final length $l=12H-m$ there are at most $6(l+1)^2$
coordinates and therefore as many queries. Directly solve for the
linear combination of targets (5) with coefficients from (6) in this
basis. The actual basis paths have polynomial-time tables by their
stored construction, with coefficients bounded by $3^l$ per input
pair by three choices at each site. Rational solution sizes are
polynomial by determinant bounds on the square subsystems. Use exact
integer answers with rational recombination before dividing by (4).
No restriction on denominators of these *internal* weights is needed.
This proves Theorem 1.

## 5. Aggregating the global sign without a sign table

For a common flip set $S$, the initial pins determine the two input
words uniquely. Retain even sets that agree at every flip. Write $a$
for the number of unflipped sites at which both bits are one. Then
$$
 L_{k,j}=\sum_{\ell=0}^{k-j}\binom{k-\ell}j
   \sum_{\substack{|S|=2\ell\\S\ {\rm retained}}}
       \epsilon_q(S)\binom{a}{k-\ell}.                           \tag{7}
$$
This follows directly by choosing the doubles and their marked subset.
It removes both choices from the communication problem.

**Proposition 2.** For arbitrary orders one can compute all the terms
of (7) with $2\ell\le h$ together at full integer precision in
polynomial space with time exponent
$$
 O\left(\log(2+N)+
 \frac{N^{7/8}+N^{2/3}h^{1/3}\log^{5/3}(2+N/h)}
 {\sqrt{\log(2+N)}}\right),\qquad 1\le h\le N .
$$
In particular this gives the $3/5$ exponent for
$h=O(N/((\log N)^{3/10}(\log\log N)^5))$, and the square-root
logarithm exponent for all layers without a restriction.

Use the histogram algorithm of [Overlap window, Theorem 1 and
Section 3](overlap-window.md), with zero at each starting wire and
the corresponding cyclic end. Require the two changes to coincide and
agreement there. These are histogram conditions. Read $a$ from
the 11-to-11 histogram cell. The extra signed factor is handled as
follows. Cut both tracks into consecutive bins starting at the chosen
origins. A cell is the intersection of one red and one blue bin. Write
$s_{ic}$ for the number of flips in cell $(i,c)$. These counts
are already guessed, and each of the two bins has the same selected
list for their cell, by the common change checks. The inversion
count is the sum of four quantities.

1. For different bins on both tracks use
   $\sum_{i<i',c>c'}s_{ic}s_{i'c'}$. Its parity uses only the
   parities of the counts.
2. Within a red bin count inversions of blue bin indices along the
   selected red subsequence.
3. Within a blue bin count inversions of red bin indices along the
   selected blue subsequence.
4. Within each cell use the actual induced inversion count, charged
   once to the red bin.

Every pair of flips falls in exactly one case. The global sign is
therefore a product of local signs and one sign determined by guesses.
No matrix of signs on whole words is passed. All signs are independent
of the auxiliary interpolation subsets used for estimating $a$.
The same signed digit reduction and bounds on wires, guesses and
local work apply. Restore the two binomial factors outside the inner
count. This proves the proposition. At the center $k=2H,j=H$ the
terms can involve up to $2H=N/6$ singles. The small-$h$ estimate
does not reach all of them at the faster exponent.

## 6. Why a direct one-index determinant fails

Consider the proposed identity
$$
              C_T(x)=C_\varnothing(x)\det A[T,T]                 \tag{8}
$$
for every $T$, with a single arbitrary matrix $A$ on the sites.
If true it would sum forced subsets by the coefficients of
$\det(I+vA)$. Already four site indices in a six-site instance
rule it out, even allowing entries algebraic over $\mathbb Q(x)$.
We also give examples for characteristic two, including the older
bordered matrix. This test is stronger than matching just the sums
at a fixed cardinality.

Here is the polynomial obstruction. Use indices $1,2,3,4$ numbered
from zero in the full permutation. Put $c=C_\varnothing$, $a_i=C_i$
and
$$
 p_{ij}=a_i a_j-c C_{ij},\quad
 u_{ijk}=c^2 C_{ijk}-a_i a_j a_k+
       p_{ij}a_k+p_{ik}a_j+p_{jk}a_i,\quad
 v_{ijk}=p_{ij}p_{ik}p_{jk}.
$$
If (8) holds and $D=cA$, then $p_{ij}=D_{ij}D_{ji}$.
The directed product $b_{ijk}=D_{ij}D_{jk}D_{ki}$ and its reversal
have sum $u_{ijk}$ and product $v_{ijk}$ by the three by three
determinant. Also
$$
        p_{24} b_{123}b_{134}=p_{13} b_{124}b_{234}.
$$
For two triangles with data $(a,b),(e,f)$ and multiplier $d$
the four possible products of roots, multiplied by $d$, are roots
of the monic quartic with descending coefficients
$$
       1,\ -aed,\ (a^2 f+e^2 b-2bf)d^2,\ -aebfd^3,\ b^2 f^2 d^4 .
$$
Therefore the two quartics for the two sides must have zero resultant.
This is a polynomial identity with no divisions, so any nonzero
specialization disproves it, irrespective of poles of a proposed $A$.

For $q=(0,1,3,4,2,5)$, set $x=1$ and reduce modulo seven.
The two coefficient lists are $(1,0,5,0,1)$ and $(1,1,0,6,1)$.
The eight by eight Sylvester determinant is 2 modulo seven.
For the binary tests use $x=1+X$ with $X^3+X+1=0$. The
[certificate](../results/paired_obstruction.json) gives nonzero
resultants encoded as 3 for the seven-site unbordered instance and
7 for the eight-site bordered instance of Alternating minors.
This excludes (8) site by site. Summing over families of subsets
without representing their individual weights remains possible.

## 7. Reproduction

From the research directory run with Python assertions enabled.

    python -B experiments/signed_central.py
    python -B experiments/signed_replay.py
    python -B experiments/signed_bins.py
    python -B experiments/paired_obstruction.py
    python -B experiments/signed_basis.py

* [Integer identities](../results/signed_central.json) and
  [program](../experiments/signed_central.py) compare 697,334
  set pairs in 873 orders through length six against the signed
  path polynomial. There are 2,616 determinant-sum evaluations
  through length five. Eight CNF examples check every assignment
  after grouping the signed path tables. The record includes the
  full permutations, turns, factors and multipliers.
* [Replay](../experiments/signed_replay.py) checks the 80 short
  selector terms by independent ternary enumeration. The
  [results](../results/signed_replay.json) check (6) on all 873
  small exteriors and a 12-site whole constant-formula example.
  Two central determinant tests at size 12 recover 220 and 65 by
  independent integer interpolation. Length budgets are checked for
  every $k,j$ in each compiled example. The tests combine the
  suffix polynomial before closing. They do not enumerate or solve
  all enlarged oracle instances.
* [Sign decomposition](../results/signed_bins.json) checks 50,512
  choices of orders, subsets and bins. On a 15-site input at
  $k=5,j=2$ the nonempty flip layers give $84,369,-176$.
  The [script](../experiments/signed_bins.py) checks their signed
  total and three more moments against the full table.
* [Obstruction program](../experiments/paired_obstruction.py)
  computes the three resultants from the two orders, including
  the bordered version. Files use [path arithmetic](../experiments/signed_paths.py).
* [Actual basis replay](../experiments/signed_basis.py) uses the
  smaller valid test parameters $m=2,H=2$ with a direct six-site
  basis followed by 16 padding steps. In this test the exterior
  has only the constant and possibly $z^2$ in its 00-to-00 entry.
  Thus $(z^2+z^4)w^2P$ suffices. The
  [40 actual queries per exterior](../results/signed_basis.json)
  recover 2 and 1. Independent comparison-minor enumeration verifies
  one nonzero query per exterior, giving $-6348,-4653$.
  This checks a small basis instance separately from the general
  sufficient choice $H=2m+6$.

The construction and running-time analysis are mathematical arguments
with finite integer certificates. They are outside the Lean project.
