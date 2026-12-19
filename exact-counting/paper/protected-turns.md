# Which counts survive a shuffle of the actual SAT turns?

We use the linear-size integer compiler of [Signed central, Section 2](signed-central.md).
The average in [Routing blocks, Theorem 3](routing-blocks.md) concerns
the cost of evaluating a shuffled order. Here we compute the *value*
after a particular shuffle with the rest of the network in place.
The difference is relevant to using those averages on fixed inputs.

## 1. A permutation that has an exact meaning

Let $n,r,s$ be the numbers of variables, clauses and literal occurrences.
Write $t=1+n+r+3s$ and $C=3^{2t}(-6)^t(-36)^r(-135\cdot54^2)^s$.
The original scalar at $12t+14r+42s$ sites is $C\#\mathrm{SAT}$.
A whole interval consists of several straight interaction blocks followed
by a turn. At the original order each interval has one free bit apart
from the first pin and the imposed opposite constraints. We may put
the intervals in any common order with the reference first. Straight
interaction endpoints follow their interval labels independently on
the two tracks. All turns still occur in common order, so this
preparation preserves the answer.

Place each variable and its opposite consecutively, in the order
$(x_i\oplus a_i,1\oplus x_i\oplus a_i)$, for an arbitrary fixed
binary mask $a$. Neither end of the full list is in a variable pair
if an extra end interval is available. This is inessential as the
second interval ends in an unpermuted turn even for the final pair.
Keep the reference and its opposite first. Call the turn **between**
the two intervals of a variable protected. Keep all other turns in
place. For $\pi\in S_n$, in blue protected slot $i$ place the
protected turn of variable $\pi(i)$. This is an actual permutation
of the original blocks, leaving all straight blocks in their slots.

**Theorem 1.** The resulting integer satisfies
$$
 \frac{P_{\pi,a}}{C}=\operatorname{sgn}(\pi)
   \sum_{x\models\Phi} [\,x\oplus a\in V_\pi\,],\qquad
 V_\pi=\{u:u_i=u_{\pi(i)}\ \text{for all }i\}.                    \tag{1}
$$

**Proof.** On both tracks the bits of a paired interval agree at the
outer ends by the unpermuted turns, or the initial pin. No straight
block changes a bit. The two inner bits are complementary by the
opposite block. A permuted turn therefore checks equality of the two
first bits from its red and blue slots and checks the same relation
on their complements. The checks are exactly the displayed fixed-space
condition. All protected turns flip. Among these turns the sign is
the sign of $\pi$. At any unpermuted flipping turn the number of
protected turns moving across it to the right equals the number moving
to the left. Their joint inversion parity is zero. Internal signs
were already applied to the open tables. Thus every surviving
assignment has a fixed additional sign. The private-spin computation
and clause cancellation of Signed central apply pointwise in $x$.
This proves (1) with the original factor, also for empty clauses,
repeated occurrences and unused variables. $\square$

After propagating pins and opposites, the number of freely enumerable
bits before private elimination is $r+3s+c(\pi)$, where $c(\pi)$
is the number of cycles of $\pi$. The true factor after private and
clause summation is supported on exactly $2^{c(\pi)}$ candidate
variable words, before testing the formula.

## 2. Two different averages and exact recovery

Fix $a$ and a word $x$, and let $k=|x\oplus a|$. The permutations
preserving that word form $S_k\times S_{n-k}$. In particular for
$n\ge3$ the **unweighted sum of the physical scalars is zero**,
even for a formula with a unique solution. Within one of the two
classes a transposition reverses sign. More generally weighting by
any polynomial of degree less than $n-2$ in the permutation matrix
entries still gives zero. Indeed each consistent monomial fixes at
most that many images, leaving at least three free sources, two with
the same bit. Swapping their images reverses the sign and respects
all specified entries. This is sharp as a uniform vanishing statement:
for a word with both colours present, fix all but one source of each
colour to its own image. Only the identity then survives on that word.

Correcting by the entire permutation sign gives instead the multiplier
$k!(n-k)!$ in the sum, hence $1/\binom nk$ in the average.
More precisely with $u^{\overline j}=\prod_{i=0}^{j-1}(u+i)$,
$$
 \sum_{\pi\in S_n} u^{c(\pi)}\operatorname{sgn}(\pi)P_{\pi,a}/C
   =\sum_{x\models\Phi}u^{\overline k}u^{\overline{n-k}} .        \tag{2}
$$
To see this, the next letter in a permutation either starts its own
cycle or is inserted after an existing letter. This proves the product
formula by induction in each colour class. The highest coefficient is
the desired count. It comes from the identity alone.

For fixed $\pi$, assign one anchor to each cycle and let $A$ be
the set of masks zero at every anchor. Then
$$
       \#\mathrm{SAT}=\operatorname{sgn}(\pi)
                          \sum_{a\in A} P_{\pi,a}/C .             \tag{3}
$$
Each word has exactly one representative because its anchor values
specify the constant-on-cycles part. This uses $2^{n-c(\pi)}$
queries with $2^{c(\pi)}$ candidate words apiece. It is an exact
way to transfer to low-cycle orders, with a matching loss in the
number of queries if evaluated separately.

## 3. A sharp support barrier, including nonlinear decoding

**Theorem 2.** Consider a fixed list of protected permutations and
masks, independent of the formula on $n$ variables. Suppose their
scalars alone, together with $n,r,s$, suffice to recover the answer
for every formula. Then
$$
                 \sum_j 2^{c(\pi_j)}\ \ge\ 2^n.                 \tag{4}
$$
This also holds for the queries made on the all-zero transcript of
a deterministic adaptive procedure in this model.

**Proof.** Use exactly $2n$ unit clauses. The first $n$ force
$x=u$ and the last $n$ force $x=v$. All sizes and the nonzero
scale are fixed, and the original answer after normalization is
the identity matrix in $u,v$. When $u\ne v$ every protected query
returns zero. A diagonal word not in any affine space $a_j+V_{\pi_j}$
gives the same transcript, but has answer one. Therefore these
spaces cover the cube. Each has size $2^{c(\pi_j)}$, proving (4).
For an adaptive procedure run the same argument on the path followed
by an unequal pair. $\square$

For a linear combination a matrix-rank version gives an additional
extension. A query may have a different fixed block arrangement,
provided fixing its $b_j$ binary indices yields a product of a
function of $u$ and a function of $v$. Even if each summand is
multiplied by an arbitrary function of $u$ times an arbitrary
function of $v$, its matrix rank is at most $2^{b_j}$. A product
of queries has the same bound with the $b_j$'s added, by expanding
the product. Subadditivity then requires the sum of these bounds
over all terms to be at least $2^n$. These statements use rational
rank, so arbitrary signed rational weights are permitted.

For the unit-clause family the physical size is $12+220n$.
A subexponential number of queries with sublinear cycle counts
therefore cannot give formula-independent recovery by (1) alone.
The result concerns that oracle interface. The unit-clause family
can of course be solved by direct comparison. A formula-aware
algorithm that sums across masks without listing them is a different
question.

## 4. Fixed wiring with an independent weight at each occurrence

Instead of changing the order, remove the constant turns, the forced
opposite factors, and a factor of 3 at each $A$ interaction. Use
value 1 for equal inputs, $z$ for unequal inputs of normalized
$A$, and $-z^2$ for unequal inputs of $B$. This is a deformation
of the **contracted tables**. Only $z=-2$ is needed to identify
the original physical evaluation. Both $A$ and $B$ use the
same parameter inside a given occurrence, but each occurrence
and each clause field can use its own parameter.

**Theorem 3.** With field parameters $v_j$ and occurrence parameters
$z_e$ the normalized scalar is
$$
 \#\mathrm{SAT}(\Phi)
 \prod_j(-v_j^2)\prod_e z_e^2(1-z_e^2)^2(1-z_e^4).                \tag{5}
$$
The equality holds coefficientwise over the integers and separately
at each fixed variable assignment with the count replaced by its
satisfaction bit.

**Proof.** A field at $y$ contributes $-v^2(-1)^y$. For a
private field spin $p$ attached to $i$, its sum is
$z(1-z^2)(1+z^2)^i$ at $i=0,1$, by adding
$-z^3 z^i+z^{1-i}$. The remaining spin $h$ contributes
$z^\ell-z^{4-\ell}$ for $\ell=x+y$, where $x$ is the
literal truth bit. Multiplying by both private sums gives the
factor in (5) for $\ell=0,1$, and zero for $\ell=2$.
Summing each $y$ now kills precisely the unsatisfied assignments.
There was no division by a parameter. At $-2$ restore
$3^{2t+2r+6s}(-6)^t$ to obtain the original scalar. $\square$

This also locates a limitation of Taylor expansion at the easily
separable or quadratic-phase values. With one common parameter
and a satisfiable input, the order of vanishing is $2r+2s$ at
zero, $3s$ at $1,-1$, and $s$ at $i,-i$, by (5).
For example at $i$, the factor $i^{x\oplus y}$ splits as
$i^{x+y}(-1)^{xy}$, and $-i^2=1$. All Taylor orders below
$s$ are zero there. The independent parameters give the same
obstruction in each untouched occurrence.

## 5. A purely integral component sum on every signed cubic instance

Suppose $n$ variables and $n$ clauses each have degree three,
counting occurrences. Parallel incidences are allowed. Let $b_e=1$
for a negative literal and zero otherwise. Let $\omega$ be a primitive
cube root of unity. Introduce a fresh edge bit $h_e$ after
summing the private spins. Define
$M_j(h)$ to indicate that the three bits at clause $j$ agree,
and $D_i(h)$ to indicate that the three bits $h_e\oplus b_e$
at variable $i$ agree.

**Theorem 4.** The complete count satisfies
$$
 3^n\#\mathrm{SAT}(\Phi)=
 \sum_h\omega^{|h|}\prod_i(1-D_i(h))\prod_j(3M_j(h)-1).           \tag{6}
$$
It also has a formula with only integer summands. Choose subsets
$A$ of variables and $B$ of clauses. Impose the equalities in
$D_i$ for $i\in A$ and $M_j$ for $j\in B$, retaining every
occurrence as a bit, even isolated ones. Reject inconsistent XOR
systems. In each connected component choose either solution. If
it has $p$ ones and $q$ zeros, give the component value
$$
                     g(p,q)=
     \begin{cases}2&p\equiv q\pmod3,\\-1&\text{otherwise}.\end{cases}
$$
Then
$$
 3^n\#\mathrm{SAT}(\Phi)=
 \sum_{A,B\ {\rm consistent}}(-1)^{n+|A|+|B|}3^{|B|}
                       \prod_{\rm components}g(p,q).              \tag{7}
$$

**Proof.** Divide out the nonzero scalar factors of Theorem 3 at
$-2$. This leaves an occurrence table and a sign $(-1)^y$
at each clause. Let $\eta=-\omega$, so $\eta^2-\eta+1=0$.
Use the auxiliary two-term table
$$
  \sum_{h=0,1}\eta^h\eta^{(1-2h)(x+y)}
       =\eta^{x+y}+\eta^{1-x-y}.
$$
At $x+y=0,1$ it is $1+\eta$, and at $x+y=2$ it is
$\eta^2+\eta^{-1}=0$. Thus after dividing by $1+\eta$ this
is exactly the occurrence table $[x+y<2]$ in Theorem 3. This
is a **new decomposition** of the summed occurrence, with a new
edge bit. It need not identify terms of the old private sum.

Summing the two colours of variable $i$ in the decomposition
gives $\eta^k+\eta^{3-k}$, with $k$ the number of adjusted
ones $h_e\oplus b_e$ there. Assign one factor $\eta^{h_e}$
to that endpoint. For the clause, use the same factor temporarily
at its endpoint to give $\eta^\ell-\eta^{3-\ell}$, where
$\ell$ counts the unadjusted ones. Correcting the double use
of $\eta^{h_e}$ leaves $\eta^{-|h|}$ globally. The variable
factor is $(\eta+\eta^2)(1-D_i)$ and the clause factor is
$(-1)^\ell(3M_j-1)$. Hence the residual phase is
$(-\eta^{-1})^{|h|}$. The ratio
$(1+\eta)^3/(\eta+\eta^2)=3$. Using conjugation to exchange
the two primitive cube roots gives (6).

Expand both products. Each consistent component contributes
$\omega^p+\omega^q=\omega^{2(p+q)}g(p,q)$, since the two
residual exponents after subtracting $2(p+q)$ are opposites
modulo three. The phases multiply to one over $3n$ occurrences.
This gives (7), independently of all orientation choices. $\square$

For fixed selected vertices, a connected component communicates
only a consistency bit, a relative orientation for each exposed link,
and the imbalance modulo three. When joining components add or
subtract their imbalances according to the imposed XOR. Once a
component closes, forget its orientation and use $g$. This does
not remove the need to track which exposed links are connected.
Equation (7) still has up to $4^n$ selected vertex sets. An
aggregation preserving those connectivity tests at the target time
exponent remains open.

## 6. Reproduction

Run the following scripts with assertions enabled in the research
directory. The first includes a slow exhaustive replay of physical
interactions, with more than six million bit assignments in its
two-variable equality test alone.

    python -B experiments/protected_turns.py
    python -B experiments/spin_fugacity.py
    python -B experiments/sixth_boundary.py

* [Protected orders](../results/protected_turns.json) checks 695,482
  permutation/word pairs, 112 compiled instances and 36 equality
  queries, using the original open tables and both exterior signs.
* [Deformation](../results/spin_fugacity.json) checks (5) with
  a common parameter coefficientwise at 31 fixed variable words,
  enumerating 26,181 assignments including private bits.
* [Components](../results/sixth_boundary.json) compares direct
  satisfaction counts, (6) and (7) on 158 signed instances through
  five variables. It uses the two integer coordinates modulo
  $1+\omega+\omega^2$, with no numerical rounding.

These are mathematical proofs and finite checks outside Lean.

## 7. An exact support theorem after cancellation on one side

Expand only the clause factors in (6). For a set $B$ of clauses
let
$$
 H_B=\sum_h\omega^{|h|}\prod_i(1-D_i(h))\prod_{j\in B}M_j(h).
$$
The complement $U$ contains clauses at which no equality is imposed.

**Theorem 5.** Write $N_U$ for the number of satisfying assignments
whose set of clauses with **all three literals true** is precisely
$U$. Then
$$
                     H_B=(-3)^{|U|}N_U .                         \tag{8}
$$
Consequently each term of (6) after expanding just the clause
factors, including its prefactor, is $3^n N_U$.

**Proof.** In the two-term representation used for (6), fix the
three literal truth bits at a clause, with integer sum $L$.
Use the same $\eta$ and the phase $(-\eta^{-1})^{|h|}$
before taking the conjugate. After summing the clause spin,
the edge factor on a truth bit $x$ is
$\eta^{h+(1-2h)x}(-\eta^{-1})^h$, hence the pair of entries
at $h=0,1$ is $(\eta^x,-\eta^{-x})$. The constant term
$-1$ of the clause factor contributes
$-\prod_x(\eta^x-\eta^{-x})$, where the product runs over
the three occurrences. This vanishes unless $L=3$, and then
equals $(1+\eta)^3$ since
$\eta-\eta^{-1}=\eta+\eta^2$ and
$(\eta+\eta^2)/(1+\eta)=\eta$. The sum of the constant term
and the $3M_j$ term equals $(1+\eta)^3[L>0]$ by the original
edge decomposition. Subtraction leaves exactly
$(1+\eta)^3[0<L<3]$ for $3M_j$. Apply the common normalization
of Theorem 4 and compare the coefficient
$(-1)^{|U|}3^{|B|}H_B$ with $3^n N_U$. $\square$

This pins down the remaining nonzero terms without a positivity
assumption on intermediate tables. The unselected clauses force
all their literals true. Opposite signs on the same variable
among them are impossible. This is the independent set condition
on the graph joining clauses that disagree on a required bit.
It includes a loop when a clause requires both values.

One can see that first cancellation locally. Fix one bit per
selected clause. At a variable sum the unrestricted occurrence
bits with weight $\omega^{\sum h_e}$, discarding monochromatic
adjusted triples. If the fixed adjusted bits already disagree
the sum is the raw product, which is nonzero. Otherwise, with
one or two free bits, subtract the single forbidden completion.
One free bit leaves a unit. With two free bits the raw free
factor is $(1+\omega)^2=\omega$, so cancellation occurs
exactly for opposite free signs. With all three free, the raw
factor is $-1$ and the two forbidden terms sum to $-1$ for
mixed signs and 2 for uniform signs. With no free bits only a
monochromatic adjusted triple is rejected. The remaining global
cancellations are determined by (8).

### A sharp upper end for a minority matching

Suppose the clauses are $\neg x_i\lor x_{p(i)}\lor x_{q(i)}$
with $p,q$ permutations and the three variables distinct at each
clause. This is the signed cubic minority-matching family up to
variable complementation and indexing. If $F$ is the set of false
variables, then each all-true clause belongs to $F$, while the
two positive positions there must lie outside $F$. Also every
satisfying assignment has $2n-|F|$ true incidences. Writing
$N_j'$ for the number of clauses with $j$ true literals,
$$
 n-3|U|=|F\setminus U|+N_2'.                                    \tag{9}
$$
Indeed $N_2'+2|U|=n-|F|$. In particular $|U|\le n/3$. At
equality $F=U$, and every clause outside $U$ has exactly one
true positive input. Therefore the map to $u=\mathbf1_U$ is
a bijection onto the binary solutions of the ordinary integer system
$$
                     u_i+u_{p(i)}+u_{q(i)}=1
                     \qquad (1\le i\le n).                      \tag{10}
$$
Conversely (10) gives these exact clause patterns and forces
$|U|=n/3$ by summation. This last layer can be evaluated in
$2^\nu\operatorname{poly}(n)$ time and polynomial space for
$\nu$ the rational nullity of (10), by assigning the free
coordinates and testing the unique rational completion.

For every slack $d=n-3|U|$, put $A=I+P+Q$, with $P,Q$
acting as the indicated row reads. The true count in clause $i$
is $2+2f_i-(Af)_i$ for $f=\mathbf1_F$. Hence
$$
              Af=\mathbf1+2\mathbf1_{F\setminus U}
                             -\mathbf1_{\{i:L_i=2\}} .           \tag{11}
$$
The right-hand correction is supported on at most $d$ positions
and has nonzero values in $\{-1,1,2\}$. Enumerate each vector
of this form once, use the same elimination and check the actual
clause patterns and slack. Distinct corrections cannot count the
same word. This gives the exact upper band through slack $h$
in polynomial space with time
$$
       \operatorname{poly}(n)2^\nu\sum_{j=0}^h3^j\binom nj.
$$
In particular this reaches exponent $3/5$ for
$\nu=O(n/(\log n)^{3/5})$ and
$h=O(n/((\log n)^{3/5}\log\log n))$. Unlike tracking proximity
to the two constant assignments, this band can have both colours
at linear density. Handling $U=\varnothing$ already includes
the problem of counting assignments with at least one true and
one false literal per clause. Equation (8) does not by itself
give a faster sum over all $U$.

[Partial summation checks](../results/clause_support.json) by
`python -B experiments/clause_support.py` compare all 216 local
inputs, and each of 7,056 clause sets across 84 instances. The
local conflict test leaves 1,120 sets and exactly 774 give nonzero
totals. The counts concern this finite sample.

## 8. The upper band with arbitrary signs

**Theorem 6.** For every signed cubic instance, complement variables
so the majority polarity is positive. Use $M_{ij}$ for the count
of negative incidences from clause $i$ to variable $j$, and
$S_{ij}$ for the positive count minus the negative count.
Use $m=M\mathbf1$, $a=S^{\mathsf T}\mathbf1$, and let $t_0$
be the number of variables of uniform sign. Define
$$
 K=2I+SM^{\mathsf T},\quad \nu=\dim_{\mathbb Q}\ker K,\qquad
 d=n+t_0-\sum_{i\in U}(2+m_i).
$$
Every satisfying assignment has $d\ge0$. Compute the exact
counts by $d$ through $h\le 2n$ in polynomial space and time
$$
        \operatorname{poly}(n)\,2^\nu\sum_{j=0}^h\binom{2n}j.    \tag{12}
$$
Thus the sufficient $3/5$ range from Section 7 applies with this
new nullity. The input need not supply a minority matching.

**Proof.** Each column of $M$ contains at most one 1. Let $f$
indicate variables set false after complementation, $u$ indicate
all-true clauses, and $v$ indicate clauses with exactly two true
occurrences. Every negative occurrence in an all-true clause forces
its variable false. Therefore $e=f-M^{\mathsf T}u$ is binary.
The clause truth counts satisfy
$$
 L=3\mathbf1-m-Sf=\mathbf1+v+2u.
$$
Since $a_j$ is 1 on mixed variables and 3 on uniform variables,
$Ma=m$. The initial all-positive assignment in these coordinates
has $2n+t_0$ true incidences. Summation and substitution give
$$
 \boxed{\ d=a^{\mathsf T}e+|v|,\qquad
          Ku=2\mathbf1-m-Se-v.\ }                               \tag{13}
$$
In particular the term $t_0$ cannot be dropped. One all-positive
triple with the same variable three times and that variable true
has $n=1,m_1=0,t_0=1,d=0$.

Enumerate the two labelled supports of $e,v$ together at total
size at most $h$. Check their weighted cost. With one fixed
rational elimination of $K$, try all binary free coordinates and
test consistency and integrality of the unique completion. Rebuild
$f$, check it is binary, and reevaluate all clause patterns,
including $u,v$ and satisfaction. Every accepted word determines
its unique $e,v,u$, so no multiplicity correction is needed.
The rank-deficient case uses the same consistency tests. Integer
minors have polynomial bit length by the determinant bound. This
proves (12). $\square$

For instance the cyclic clauses
$\neg x_i\lor x_{i+1}\lor x_{i+2}$ have nullity at most two by
the order-two recurrence. At $3\mid n$, the zero-slack solutions
are the three rotations of the repeated word $100$ in the false
bits. This algorithm also allows unrelated permutations whenever
the measured nullity is small. The estimate deteriorates if $K$
has many free coordinates or the slack is linear.

The [exact replay](../results/clause_slack.json) from
`python -B experiments/clause_slack.py` checks the complete map
from variable words to slacks against rational elimination and
support enumeration for 176 instances on one through eight variables.
There are 50, 143, 246 and 399 accepted assignments at slacks zero,
one, two and three, respectively. The replay includes parallel
incidences, loops in the conflict test and pure-sign variables.
