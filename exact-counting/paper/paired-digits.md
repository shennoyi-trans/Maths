# Two local expansions of the six-port sum

Let $A$ be the $k$-square multiplicity matrix in
[Paired transport, Theorem 9](paired-transport.md).
Its row and column sums are three, and $\det A$ is odd.
Write $N(A)=[X_1^2\cdots X_k^2]\prod_i(AX)_i^2$.
We use **all** contributions to each digit, not only the
terms where the two copies chose the same edges.

## 1. A ternary digit algorithm

**Theorem 1.** For any integer $k$-square matrix, not
necessarily invertible, the quantity $N(A)$ is congruent to
$\det(A)^2\bmod 3$. More generally for $1\le h\le k$
we can compute $N(A)\bmod 3^h$ in time and space
$$
                  2^{O(h\log(2+k/h))}\operatorname{poly}(k,B)
                                                                  \tag{1}
$$
where $B$ bounds the input bit lengths. If
$d=\operatorname{nullity}_{\mathbb F_3}A$ then
$3^{\lceil 2d/3\rceil}\mid N(A)$.

**Proof.** Treat the target as the matrix element of a linear
substitution on homogeneous degree $2k$ monomials. Write an
exponent state as $\alpha$ and put
$$
                  c(\alpha)=\sum_i\lfloor\alpha_i/3\rfloor.
$$
The target and source are both $(2,\ldots,2)$, of cost zero.
Factor $A$ into elementary swaps, scalings (possibly zero)
and shears over $\mathbb Z/3^h$. This uses polynomially many
operations. At each stage choose an entry of least valuation,
move it into first position, absorb its unit by a row scaling
and clear the column and row by adding multiples of the pivot.
All clearing operations are invertible, and zeros are left in
the final diagonal when needed. Thus exactly $d$ diagonal
entries have positive valuation, counting zero.

In a shear a power $a$ at the first coordinate sends $j$
units to another coordinate of power $b$, at coefficient
$\binom aj t^j$. Its valuation is at least
$$
  \lfloor a/3\rfloor-\lfloor(a-j)/3\rfloor-\lfloor j/3\rfloor
          \ \ge\ c(\alpha)-c(\alpha').
$$
The first inequality counts multiples of three in the factorials,
with higher powers yielding nonnegative additional terms. The
second uses $\lfloor(b+j)/3\rfloor\ge
\lfloor b/3\rfloor+\lfloor j/3\rfloor$.
Permutations and diagonal scalings cannot decrease cost.
Consequently any path visiting cost at least $h$ returns to zero
with coefficient divisible by $3^h$. At $h=1$ the only allowed
state is the initial one. Each shear contributes one, every scaling
contributes its square, and swaps also contribute one. This is the
claimed determinant congruence.

At the diagonal step a state of cost $c$ has at most $2(k-d)+3c$
units on the $k-d$ unit coordinates. Thus its coefficient
pays at least $\max(0,2d-3c)$ powers of three at this step
and at least $c$ after it. The minimum of
$c+\max(0,2d-3c)$ is $\lceil 2d/3\rceil$, as required.

For the running time, write each exponent as $3q_i+r_i$.
At cost $c<h$ one has $\sum q_i=c$ and
$\sum(2-r_i)=3c$. Thus there are at most
$$
       \sum_{c<h}\binom{k+c-1}{c}\binom{k+3c-1}{3c}
              \le 2^{O(h\log(2+k/h))}
$$
states. A dynamic program over these states gives (1) directly
with comparable space. For **polynomial space**, a balanced
recursion over the polynomially many elementary operations,
enumerating the same midpoint states but computing the left
and right entries one at a time, gives the unconditional bound
$$
          2^{O(h\log(2+k/h)\log(2+k))}\operatorname{poly}(k,B).
                                                                    \tag{2}
$$
The decomposition can be implemented with $O(k^2+k)$
elementary operations independently of bit lengths. End states
and the accumulated sum per level take polynomial space.
This proves both complexity bounds. $\square$

## 2. A binary expansion that keeps only one small set

Suppose $\det A$ is odd. There is an exact full-precision
identity with an exterior product of just two arrays of small
minors. Write $V$ for the $2k$ ordered vertices with one
shore first. Put the entries of $A$ on edges between the
shores. Let $P(S)$ be the Pfaffian of the corresponding
skew matrix on $S$, with weights above the diagonal, and
$F(S)$ the unsigned weighted perfect matching sum (zero on
unbalanced sets). Write $N(S)$ for the original squared-linear
coefficient on the submatrix on $S$, zero on unbalanced sets.
Use the empty value one. For simplicity in this section the
graph is unweighted with parallel edge identities, so the
entries of $A$ are multiplicities.

Use the exterior product of even arrays
$$
  (a*b)(S)=\sum_{D\subseteq S,\ |D|\ {\rm even}}
                    \epsilon_S(D)a(D)b(S\setminus D),
$$
where the sign moves the increasing $D$ before its increasing
complement. Let $\bar P$ be the array for the negated skew
matrix. Define
$$
                         G=N*\bar P.
$$

**Theorem 2.** For every $S$ of size $2j$,
$2^{\lceil j/2\rceil}\mid G(S)$. For $1\le h\le k$,
$$
 N(V)\equiv
     \sum_{\substack{S\subseteq V\\ |S|\le4(h-1),\ |S|\ {\rm even}}}
           \epsilon_V(S)G(S)P(V\setminus S) \pmod{2^h}.          \tag{3}
$$
One may divide by the odd $P(V)$ and express every large
complement by a minor of the **same** inverse matrix.
The algorithm costs $2^{O(h\log(2+k/h))}\operatorname{poly}(k)$
time and polynomial space. Formula (3) itself works without the
oddness promise.

**Proof.** The Pfaffian array is the exterior exponential of
the weighted two-form, so $P*\bar P=1$. Directly every
nonempty matching in that product sums to zero after distributing
its edges between the two arrays. Hence $N=G*P$ exactly.
For divisibility expand $N(D)$ in cycles and doubled edges as
in [Paired transport, (21)](paired-transport.md). In $G(S)$
fix the disjoint cycles and their support $U$, with $l$
vertices on each shore. They must be on the $N$ side,
supplying $2^l$. On $S\setminus U$ fix one matching and
sum over the allocation of its edges between the doubled
part of $N$ and the ordinary matching in $\bar P$.
Each doubled edge of $N$ is a single choice of edge identity,
so its weight is the same as an ordinary edge. The shuffle
between $U$ and its complement gives an additional sign:
an edge allocated to $\bar P$ crosses the boundary of $U$
with parity given by the number of $U$-vertices between
its ends. Account for this by negating that edge on the
$\bar P$ side when this number is odd.

For completeness, relative to the sign of the fixed matching
on $S\setminus U$, a choice $B$ of doubled edges contributes
the sign
$$
 (-1)^{\,|\bar B|+
       \sum_{e\in\bar B}m_e+\operatorname{cr}(B)},
$$
where $m_e$ counts intermediate vertices of $U$, $\bar B$
denotes edges assigned to $\bar P$, and $\operatorname{cr}(B)$
counts interleaved pairs within $B$. This follows by moving
the two edge lists past one another and noting that the $N$
list has no internal Pfaffian sign. Expand each crossing sign
within $B$ as $1-2$, and each intermediate parity factor
on $\bar B$ as $1-2[m_e\ {\rm odd}]$. Every unmarked edge
sums to zero by the factor $(-1)^{|\bar B|}$. A mark forces at
most two edges to a fixed side, hence at least
$\lceil(j-l)/2\rceil$ marks are needed. With $2^l$ this
proves the claimed divisibility. This version explicitly keeps
the shuffle against the removed cycles.

To evaluate a small $N(D)$ use ordinary tensor-product
interpolation at $0,\ldots,2|D|$ only if the resulting
space of grid points is affordable. Instead, since total
degree is exactly twice the number of variables, apply the
second finite difference at $0,1,2$ in each variable and
divide by two per variable. A contributing monomial must
have all exponents at least two and hence exactly two. This
costs $3^{|D|/2}\operatorname{poly}(k)$ by integer arithmetic.
Compute each small $G(S)$ from its definition, streaming all
subsets. Large Pfaffians are signed bipartite determinants.
After division by the full Pfaffian use the complementary
minor identity: for left deletions $I$ and right deletions
$J$ in one-based indices,
$$
   \det A[I^c,J^c]/\det A=
         (-1)^{\sum I+\sum J}\det A^{-1}[J,I].
$$
It follows by block elimination after moving the deleted rows
and columns first (or a formal diagonal perturbation after
permutation if a complementary block is singular). The
Pfaffian of a balanced $2t$-set is its bipartite determinant
times $(-1)^{t(t-1)/2}$. Thus all signs are explicit and
denominators odd. Summing the subset bound proves the cost.
$\square$

For example (3) attains the target exponent for
$h=O(k/((\log k)^{3/5}\log\log k))$ at polynomial space.
Full precision can require a linear number of bits. The ternary
and binary formulas give independent checks of low digits,
and neither low-digit bound by itself recovers the entire
integer within the desired time.
