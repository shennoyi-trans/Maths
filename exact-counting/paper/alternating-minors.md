# Summing alternating subsets by determinants and isolating the central correction

Use the pinned two-track model of [Parity layer](parity-layer.md).
All sums in the algorithms are over the binary field. Fix a starting
wire on red, with bit zero, and linearize blue at an arbitrary wire.
The input consists of two permutations of $n$ sites. Let $p_k$
denote the parity of the number of size-$2k$ subsets admitting a
common cyclic alternating colouring, counted once per subset, $k>0$.

**Main results.** One determinant sums all completions of one colour.
Another determinant sums both colours if repeated sites are allowed.
We give two exact algorithms for the corrections to this relaxation.
For $n=6k$, even the **single central correction** on $6n$ sites
suffices to recover $p_k$ using $O(n^2)$ calls in polynomial time.
This last step uses two finite polynomial identities verified by the
explicit paths below. It does not assume a time lower bound.

## 1. One colour fixed

Call the first selected site on red colour A, then alternate B,A,B.
Fix the $k$ sites of A. On red take the $k-1$ open gaps between
consecutive A's and the final tail after the last A. Sites before
the first A are unavailable. On blue take the $k$ cyclic gaps
between successive A's. Form the $k$-by-$k$ matrix whose entry
is the cardinality of the intersection of the two gaps.

The number of completions is the permanent over the integers.
Each B must use one gap on each side, and the choices for distinct
matched gaps are disjoint. Modulo two the result is the determinant.
An arbitrary weight of a B site can be included by summing its
weight in place of the cardinality. This eliminates the entire
second colour after the first is fixed. It costs
$\binom nk\operatorname{poly}(n)$ in polynomial space over all A.
The red tail convention is essential for counting once.

## 2. Simultaneous summation

Let $R_{ij}=[i<_R j]$ and $B_{ij}=[i<_B j]$ be the two strict
order matrices. Independently take two sets $A,D$ of size $k$,
using $D$ for the sites of colour B. Allow them to overlap.
Read a double site in the order B then A on **both** tracks. Define
$$
  b(A,D)=\det R[A,D]\,
  \det\begin{pmatrix}B[A,D]&\mathbf 1\\ \mathbf 1^t&0\end{pmatrix}.
$$
This is the indicator that red alternates starting in A and blue
alternates cyclically, with the stated tie convention.
Indeed, sort the rows by the track order of A. A column has a prefix
of ones of length equal to the number of strictly earlier A's.
For red, independence requires the lengths $1,\ldots,k$ once
each. For blue the extra column identifies lengths zero and $k$
after taking the quotient by the all-ones vector on the first $k$
coordinates. The bottom entry 1 on every ordinary column makes the
$k$ resulting distinct types independent, by taking consecutive
differences. Repetition gives dependence.

Write
$$
 c_e=\sum_{|A|=|D|=k,\ |A\cap D|=e} b(A,D),\qquad
 m_j=\sum_e\binom ej c_e .
$$
Then $p_k=c_0=\sum_{j=0}^k m_j$, and $c_k=m_k=0$ because
the very first red symbol cannot be B. A correction of order $j$
marks $j$ of the doubles. It still allows other doubles.

For a forced subset $T$ of size $j$, let $E_T$ be diagonal on
the sites plus a dummy, with ones except for zeros on $T$ and
the dummy. Put
$$
 R_x=\begin{pmatrix}xR&0\\0&1\end{pmatrix},\qquad
 B_*=\begin{pmatrix}B&\mathbf1\\\mathbf1^t&0\end{pmatrix}.
$$
Then
$$
 m_j=\sum_{|T|=j}[x^k]\det\begin{pmatrix}
                  E_T&R_x\\B_*^t&E_T
              \end{pmatrix}.                                      \tag{1}
$$
Expand using the subset of diagonal entries actually taken. The
remaining indices on each shore include $T$ and the dummy.
The off-diagonal product forces equal shore sizes and supplies
exactly the two minors above, with one $x$ per ordinary row on
the first shore. Every pair is counted once per choice of marked
doubles. In particular $m_0$ takes polynomial time. Computing
through $m_h$ takes $2^{O(h\log(2+n/h))}\operatorname{poly}(n)$
in polynomial space. Take zero for the entropy term at zero.

### A common sparse system and paired principal minors

Denote the matrix in (1) for $T=\varnothing$ by $M$, and
temporarily replace the bottom right entry of $B_*$ by a variable
$y$. Work over the rational function field in $x,y$.
The determinant is nonzero there. At $x=0$ it is $y$ by
the same expansion, even when the original blue order would make
the unperturbed determinant identically zero.

Replace each ordinary top row except the last in red order by its
sum with the next original row. Replace each ordinary bottom row
except the first in blue order by its sum with the previous original
row in blue order. Call this determinant-one operator $H$.
Now $S=HM$ has at most three nonzeros per ordinary row. The two
dummy rows together have at most $n+2$ nonzeros. The red and
blue order matrices have become single-neighbour entries. Let $J$
inject the $2n$ ordinary coordinates, red first, into the full
$2n+2$ rows. Compute once
$$
                  K=I_{2n}+J^t S^{-1} HJ .
$$
For each site set $T$, let $D(T)$ consist of both copies of its
indices. The summand determinant in (1) is
$$
        \left.(\det S)\det K[D(T),D(T)]\right|_{y=0}.              \tag{1a}
$$
Indeed each forced site toggles two diagonal entries in $M$.
Writing $U=J_{:,D(T)}$, factor $S$ out of $S+HU U^t$,
then use $\det(I+AB)=\det(I+BA)$ by block elimination.
The product before specialization is a polynomial of degree at
most one in $y$, even at a pole of the inverse. Clear denominators
before setting $y=0$. For example, two distinct nonzero values of
$y$ suffice over a fixed binary extension while keeping $x$
formal, by the constant term above. Equivalently one can evaluate
at a polynomial-size field grid, avoiding the at most $n$ bad
$x$'s for each nonzero $y$, then interpolate. Formula (1a)
retains the dependence of both tracks on a **common** choice of
$T$. The inverse itself need not be sparse. Ordinary sums of all
principal minors of order $2j$ also include unpaired indices.

[Paired-minor verification](../experiments/paired_minors.py)
checks (1a) at a nonsingular field point with two values of $y$
against the independent polynomial computation for every set
of forced sites through length five starting at length two.
The [884 finite comparisons](../results/paired_minors.json)
include one full sparse system and both corresponding kernels.
Run with `python -B experiments/paired_minors.py`.

## 3. The other end

Introduce the open table, with red the low bit,
$$
        U(z,w)=I+z(E_{03}+E_{30})+wE_{33}.
$$
Let $P(z,w)$ be the pinned contraction. Then
$$
           c_e=[z^{2k-2e}w^e]P(z,w).
$$
A single letter flips both equal incoming bits, while a double
requires incoming 11 and restores it, exactly the B,A convention.
To compute $m_j$, delete its $j$ marked doubles while keeping
the sites available for reinsertion. Enumerate the two residual
sets of size $k-j$ independently, with overlap allowed. Check
their two alternating words and retain the incoming bits at each
site. On the empty residual word use both initial blue bits and
red zero. Otherwise the first letter fixes the blue bit. Let $a$
count unused sites with both incoming bits one. Multiply by
$\binom aj$. This is exact as each reinserted double leaves both
states unchanged and different reinsertion sets give different
marked pairs. The cost is $\binom n{k-j}^2\operatorname{poly}(n)$.

Thus for any fixed $0<\eta<1$, both ends with
$\min(j,k-j)\le n/((\log n)^\eta\log\log n)$ together fit
exponent $O(n/(\log n)^\eta)$. This includes $\eta=3/5$.
The intervals leave a linear middle for $n=6k$.

## 4. A surviving interior contribution

With identical orders the expanded alternating word must be
$(AB)^k$. Choose $e$ of its $k-1$ internal BA joins to
merge. The remaining $2k-e$ symbols or pairs occupy distinct
sites. Thus $c_e=\binom{k-1}e\binom n{2k-e}$ modulo two.
First choosing the $j$ marked joins and summing over all other
merges gives
$$
             m_j=\binom{k-1}j\binom{n+k-1-j}{2k-j}\pmod2
$$
by the binomial convolution. When $n=222,\ k=37$ only $j=4$
is odd, by direct substitution for $0\le j<37$.
Doubling $n,k$ forces the new $j$ even for a nonzero term,
since the second upper index is even for odd $j$ and the
lower index is odd. For even $j$ the formula reduces to the
old one at $j/2$, by expanding $(1+x)^{2b}=(1+x^2)^b$.
This gives a family with only $j=4\cdot2^a$ surviving, out of
$k=37\cdot2^a$. It rules out discarding the whole interior.
Identical orders themselves are easy.

## 5. The central correction recovers the original parity

**Theorem.** Given any instance of size $n=6k$, recover $p_k$
by XOR of at most $6(30k+1)^2$ answers for $m_{3k}$ at size
$36k$ with new half-size $6k$. Only one common path at the
linearization cuts is inserted. The orders on the old sites are
preserved. Construction time and space are polynomial.

**Finite lemma.** On 30 sites with red order fixed there are lists
of 532 and 682 blue orders, respectively, whose open $U$-tables
sum to
$$
                 z^6w^2 I,\qquad z^4w^3 I.                        \tag{2}
$$
The [explicit lists](../results/collision_paths.json) and
[checker](../experiments/collision_paths.py) are part of this
computer-assisted lemma. The following gives a short way to
independently check every coefficient. Track red minus blue
as ordinary integers. It is conserved, so the open table has
only diagonal entries $a,b,c,d$ and flips $e,f$ from 00 and
11 respectively. Each listed order starts from a permutation of
four sites and then adds each next site at either blue end, always
at the end on red. For the four-site seed enumerate the flip subset
and the four input pairs. If the incoming bits agree at every flip,
the contribution is $z^{\#\mathrm{flips}}(1+w)^v$ where $v$
counts unflipped sites with incoming 11. For append and prepend
on blue, respectively, update the six entries to
$$
\begin{split}
 &(a+ze,b,c,(1+w)d+zf,za+(1+w)e,f+zd),\\
 &(a,b+zf,c+ze,(1+w)d,e+zc,f+zb).
\end{split}
$$
These follow by ordinary matrix multiplication and by transposing
the blue ports before and after multiplication for prepend.
XOR the resulting six polynomials over each list. Equivalently
replay full matrices with coefficients represented by sets of
exponent pairs, as in the checker. The identities are exact
polynomials before any degree selection.

**Proof of the theorem.** Concatenate $j$ copies of the first
sum and $k-j$ of the second. For each $0\le j\le k$ the result
is $z^{4k+2j}w^{3k-j} I$. Insert between the original path and
the pinned input. The red pin stays on the original side. Every
old double count $e$ at half-size $k$ now has half-size $6k$
and double count $3k+e-j$. No other original half-size contributes.
The new central answer for that combination is therefore
$$
               y_j=\sum_{e=j}^k\binom{3k+e-j}{3k}c_e .
$$
This is unit upper triangular. Invert it over the binary field
to obtain $c_0$, or use weights
$\alpha_j=\binom{3k+1}j\bmod 2$ in $\sum_j\alpha_j y_j$,
by the binomial series for $(1+x)^{-3k-1}$.

To avoid enumerating products of lists, keep a basis of actual
concatenations at each length. Form candidates by adjoining
one path from either list to each retained basis path, and keep
an independent subset using binary elimination. Bilinearity
proves span preservation for every prefix. The six entries have
degrees at most $30k$ in each variable. Hence at most
$6(30k+1)^2$ actual permutations suffice, including for the
final weighted sum of the monomial targets. Solve once for this
target in the retained basis and use only the indicated queries.
No physical query is a weighted table. $\square$

By [Parity layer, Theorem 1](parity-layer.md), a solver for that
single central moment at the $3/5$ exponent would give the same
exponent for CNF parity at linear input size. The reduction does
not provide such a solver. Equations (1) and (2) separate a
polynomial determinant computation from the still unresolved
simultaneous sum over a linear number of paired deletions.

## 6. Reproduction

Run from the research directory with Python assertions enabled.

    python -B experiments/alternating_minors.py
    python -B experiments/collision_paths.py
    python -B experiments/collision_replay.py

The [first record](../results/alternating_minors.json) compares
the two minor tests, direct pinned walks, gap completions and
both moment formulas at 153 orders of lengths two to six and
423 positive even layers. It includes 82,654 ordered pairs of
colour sets and 2,817 polynomial determinants. The larger examples
only check the stated end layers. The [second record](../results/collision_paths.json)
stores every physical order for (2). The [third record](../results/collision_replay.json)
checks 120 six-site exteriors against the individual 36-site answers.
At this size the central coefficient uses exactly three doubles,
since $\binom h3$ is even for $4\le h\le6$. The extra second
list contributes zero in total at $k=1$ since $c_1=0$.
For sizes 12 and 18 the replay uses the combined paths and the
full binomial transform. On the final 18-site example
$c=(1,0,1,0)$, $y=(0,0,1,0)$, and the combining vector is
$(1,0,1,0)$. The correct answer is one. An earlier test loop
stopped at $3k$ total doubles, confusing the marked count with
the total. This case detected the error. The loop now runs through
$6k$ and separately checks the residual-set formula and every
transformed entry. It also checks triangular inversion through
$k=100$. The general basis compression is proved by induction,
not benchmarked at growing size. These are arithmetic checks and
a mathematical reduction outside the Lean width project.
