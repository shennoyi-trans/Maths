# Complete counts behind two orders of the same two blocks

Use the actual 17-vertex copy of [Kernel digits, Section 7](kernel-digits.md).
Its normalized four-by-four table is $V$. A row is the pair
$x+2y$ of current red and blue bits and a column is the pair
of successor bits on the two respective cycles. For a network
on $N$ copies let $X$ denote its integer contraction using
$V$. The positive-graph count is $2^{18N}X$, also the solution
count of a physical cubic formula by [Positive four, Section 1](positive-four.md).

A five-copy segment uses the red path $01234$ and the blue
path specified by a permutation. Take just
$$
                  A=03421,\qquad B=12430 .
$$
The same symbols denote the open matrices, with the first
input on each path and the two external successor bits fixed.
Joining paths on both colours in the same order multiplies
the matrices. A switch consists of **ten** copies, with just
two choices $C=AB,\ D=BA$. Each choice uses exactly one
of each segment. The red order is unchanged. The switches
can be arranged in different cyclic orders on the two tracks.

**Theorem 1.** Let $\Phi$ have $n$ variables and $n$ clauses,
three distinct variables per clause, every variable occurring
three times, and arbitrary signs. For $2\le b\le n$, its
complete count is deterministically recoverable in polynomial
space apart from the oracle's space, with polynomial work per
query and
$$
   \log_2(\#\text{queries})=O(n\log(2+b)/b),\qquad
   N=O(n\log(2+b)).
$$
All queries are physical two-cycle graphs of the **same size**.
They have the same two orders of switch locations. Only the
binary choices at the switches vary. It suffices to return
$$
                     X\bmod 2^{112n+1}.                         \tag{1}
$$
One can also use the complete $X$. All queried graphs have
the same combined binary four-form in the common basis of
Kernel digits, with ordered boundary at most seven.

**Theorem 2.** The same size and query bounds apply separately
to the following two coefficient problems. Write
$F_{ij}=[i+j=3]$, $R=(V-F)/2$, and use $F+t(V-F)$
at each physical copy. A mark means choosing the term with $t$.

1. Return the coefficient of $t^N$ on the same switch family,
   divided by $2^N$. This is the sum with **every** site marked.
2. Use a five-site segment per letter. Let $A(t),E(t),B(t)$
   denote the segments $03421,04231,12430$, respectively.
   Each letter is a signed difference $E(t)-A(t)$ or
   $B(t)-A(t)$. Return the coefficient with **exactly two
   marks per five sites in total**, equivalently
   $[t^{2N/5}]$ of this signed contraction. Every nonzero
   contribution at that degree has two marks in *each*
   segment.

In either case a residue modulo $11^{7n+1}$ of the specified
integer suffices. The second oracle includes the alternating sum
in its definition. Expanding its signs into ordinary queries
one by one would have exponential cost. The first oracle uses
an ordinary coefficient without an outer signing. Neither
coefficient is being obtained by truncating a single value
at $t=1$.

## 1. The target tables

Make one site per occurrence. The red cycle visits triples in
variable order, the blue cycle visits triples in clause order.
Within a triple use any fixed order of its three occurrences.
At one site let $f$ be the unique value falsifying its literal,
and let $r,s$ indicate the last red and blue positions of the
respective triples. The eight possible target tables are
$$
 T_{x+2y,x'+2y'} =
 [y=0\ \text{or}\ x=f]\,[r=1\ \text{or}\ x=x']\,
 [s=1\ \text{or}\ y=y']\,(-1)^{sy}.                           \tag{2}
$$
The first two links inside each triple enforce one shared bit.
The outgoing link at the end leaves the next triple free.
Summing a clause bit gives one minus the indicator that every
literal there is false. Thus the contraction is exactly
$\#\Phi$, even when the incidence graph has several components.
No numerical coefficient in (2) is a physical input. We
interpolate these tables using only actual path substitutions.

A word of length $l$ replaces a site by its two directed paths,
and both external predecessors and successors keep their own
colours. Substitution preserves the single cycle on each track.
Equal lengths for all words guarantee identical inventories.
Inside a switch the two five-site blocks have fixed sizes,
so swapping them on both paths is represented physically by
the two blue patterns on consecutive red intervals. In fact
all expanded lists have the same inversion count relative
to the red order, with starts aligned at switch boundaries:
between two ten-site intervals the contribution is either
zero or 100, and within each it is $5+5$. The starts for
this statement are fixed consistently across queries.

## 2. A finite matrix certificate

For a local table $U$ and permutation $q$ of five sites,
the following small sum computes the exact open block. Let
$x_5$ be the external successor pair. Sum over
$x_0,\ldots,x_4\in\{0,1,2,3\}$ with
$(x_0\bmod2)+2\lfloor x_{q_0}/2\rfloor$ fixed to the desired
row. The summand is
$$
    \prod_{i=0}^4 U_{x_i,\,(x_{i+1}\bmod2)+
                           2\lfloor x_{\operatorname{next}_q(i)}/2\rfloor},
$$
with the final successor on the blue list also 5. This gives
the physical integer matrices and every modular check below.

We use three alphabets, one per assertion, always taking
**all sixteen four-letter words** as equal-size generators.
In lexicographic order the two letters are as follows.

| case | first letter | second letter |
|---|---|---|
| ordinary | $C$ | $D$ |
| all marked | $C$ computed with $R$ | $D$ computed with $R$ |
| two per five | $[t^2](E-A)$ | $[t^2](B-A)$ |

For the last row, the constant matrix is the two-bit flip
on each length-five path. In the linear term, one distinguished
site uses $V-F$, with all other bits transmitted by flips.
Its row and column are both toggled by the same two parities,
the positions of that site in red and blue order modulo two.
For each of the three permutations the counts of
$(0,0),(0,1),(1,0),(1,1)$ are $2,1,1,1$.
Thus the constant and linear terms agree **over the integers**.
Multilinearity now proves the coefficient interpretation,
including the exact density and the two separate track orders.

### 2.1 Binary directions

For the ordinary alphabet work projectively modulo $2^{37}$.
Let $J=DC^{-1}$ and form its conjugates by words in $C,D$
of length at most three. These elements are ratios of equal
four-letter words: append a common suffix to $wD,wC$
to make their lengths four. All matrices are invertible since
$V\bmod 2=F$ and each switch is the identity modulo two.

Normalize a ratio by dividing by its top left entry. At level
$j$ a normalized matrix $Y$ equals $I\bmod 2^j$.
Encode $(Y-I)/2^j\bmod2$ as a 15-bit vector in row-major
order omitting the first entry, least significant bit first.
At level 36 the following hexadecimal masks are attained:
$$
 1,3,6,a,17,2e,6c,c0,185,330,4c8,924,10c2,2d2d,57ce .
$$
Their leading bits are all distinct. To reproduce, start with
the singleton list $J$, three times prepend the list of
conjugates of the current list by $C,D$ in that order per
entry. For each resulting ratio normalize, find the first
nonzero level and the leading bit. If the pivot exists,
multiply by it and repeat. Otherwise store this pivot and
insert its square recursively. Stop at the identity modulo
$2^{37}$. Every stored matrix is a group word and every
collision increases the level or lowers the leading bit.
The [record](../results/two_track_dense.json) includes the
pivots' level counts and final masks in its switch section.

### 2.2 Odd directions

For each coefficient alphabet work modulo $121$. Let $W_i$
be the sixteen matrices in lexicographic order, starting with
$W_0$. They are invertible modulo 11. For $1\le i\le15$
put $Y_i=(W_iW_0^{-1})^{e_i}$. Start with
$e_i=\operatorname{lcm}_{1\le j\le4}(11^j-1)=1947120$.
If $Y_i\ne I\bmod 11$, multiply the exponent by 11.
For the all-marked alphabet this occurs at $i=11,13$.
For the two-per-five alphabet no change is needed.
In each case $Y_i=I\bmod11$, and the fifteen rows
$$
          (Y_i-(Y_i)_{00}I)/11\bmod 11
$$
with the first coordinate removed have rank 15. The record
stores all sixteen matrices, exponents and rows in
the switch sections marked and two_fifths. Interpolation of
the degree-five block at $0,\ldots,5$ is integral modulo 121
because all node differences are units. A direct additional
check shows that the sixteen unpowered matrices are linearly
independent modulo 11 in all three cases.

## 3. Short words of one common length

Use $(p,a)=(2,36)$ for Theorem 1 and $(11,1)$ for
Theorem 2. Let $\Gamma$ be generated projectively by the
ratios of the sixteen generators. At level $j\ge a$, classes
trivial modulo $p^j$ reduce modulo $p^{j+1}$ by their
first difference from the identity. Multiplication adds
the fifteen coordinates after removing the scalar direction.
Raising to the $p$-th power carries them unchanged to the
next level, since $p$ is odd or $j\ge2$ at two.
Section 2 therefore shows by induction that the finite ratio
group at every precision $u\ge a$ contains the full subgroup
$K_u$ of classes trivial modulo $p^a$.

We spell out the external result used to obtain logarithmic
length. Apply [Salehi Golsefidy, Super-approximation II,
Theorem 1](https://arxiv.org/pdf/1602.00409#page=2) to the
finite symmetric list of ratios acting by conjugation on the
sixteen-dimensional matrix space. This action kills precisely
the scalars even over the finite quotient rings, by commuting
with all matrix units. The determinants of the generators
are units at $p$, so the rational action and its inverse have
denominators prime to $p$. The ratio group is infinite by the
unbounded congruence images. Its algebraic closure in this action
is the full projective group. Indeed the $p$-adic closure
contains the principal neighbourhood by the finite reductions.
Any polynomial relation on the action would hold there. Pull
back to ordinary matrices and clear determinant denominators.
The result vanishes on an open product of sixteen infinite sets
of entries, hence identically. The conjugation image is the
connected perfect group $\mathrm{PGL}_4$: equivalently it is
the automorphism group of the full matrix algebra, as can be
seen by taking a nonzero vector in the image of the first
diagonal matrix unit and applying the images of the first
column units to obtain a basis. It is connected by the image
of $\mathrm{GL}_4$, and over an algebraically closed field
every invertible matrix is scalar times a determinant-one
matrix. Elementary shears generate the latter by elimination
and each shear is a commutator using a third index.
The theorem therefore gives a uniform upper spectral gap on
the finite ratio groups.

Here it matters that the oracle sees only positive generator
words **of the same length**. At level $u$ let $G_u$ be the
finite group of the sixteen generators and $D$ the average
of their left translations. The operator $DD^*$ averages
all ordered ratios. Its Dirichlet form dominates a constant
times that of the symmetric ratio set. On each orbit of the
ratio group there is the same upper gap. On the orthogonal
complement of functions constant on $K_u$-cosets the norm
of $D$ is thus bounded by a constant less than one: this
subspace is invariant under translations and their inverses
since $K_u$ is normal, and it is orthogonal to the
ratio-invariant functions.

The index of $K_u$ in $G_u$ is bounded by a constant $J$,
the order of the ambient finite projective group modulo $p^a$.
On this quotient a length-$l$ random walk from the identity
gives mass at least $16^{-J}$ to every reached coset. Indeed
the support size never decreases, since each generator is a
permutation. If the size stays fixed, each generator maps the
previous support onto the new one and minimum positive mass
cannot decrease. On a strict growth step it drops by at most a
factor of sixteen. There are at most $J$ such steps.

Starting with a point mass, the counting-measure two-norm
error from uniformity within each coset is at most $\beta^l$
for a fixed $\beta<1$. Since $|G_u|\le p^{16u}$, for all
$l\ge C u$ this is smaller than $16^{-J}/|G_u|$.
Consequently every class in $K_u W_0^l$ occurs as a positive
word of length exactly $l$ in the sixteen generators. For
$u=O(\log(2+b))$ enumerate every word at each length until
the required finite grid below is found. This is polynomial
in $b$, with no spectral constant needed by the algorithm.
The constants in this existence bound are large and the
enumeration is not intended as a practical solver.

## 4. Precision cost of singular targets

Split the $3n$ sites into batches of identical tables (2) of
size $s\le b$, using $O(n/b+1)$ batches. Let $k$ be least
with $p^k>b$, and take $u=a+k$. Use the same length $l$
from Section 3 for all batches. Put $W=W_0^l$.
Choose one physical word for each vector $j$ of fifteen
nonnegative integers of total size at most $b$, whose
matrix $M_j$ after right multiplication by $W^{-1}$ and
normalization of entry 00 is
$$
        M_j W^{-1}=v_j (I+p^a Z_j),\qquad
        (Z_j)_{00}=0,\quad Z_j\equiv j\bmod p^k .
$$
Use row-major coordinates away from 00. The $v_j$ are units,
and these are identities with the **actual** local rational
entries. Existence follows from the coset coverage above.
Every target matrix $I+p^a Z$ for this grid is invertible
locally since it reduces to identity.

With all other sites fixed arbitrarily, let $f$ be the
homogeneous degree-$s$ contraction polynomial of the batch.
Set $Q(Z)=f((I+p^a Z)W)$. Use indices of total size at most
$s$ and the basis $\prod_i\binom{Z_i}{e_i}$. The square
evaluation matrix on the actual $Z_j$'s is unit lower
triangular modulo $p$ in increasing total size. Indeed the
coefficient of $X^r$ in $(1+X)^x$ for $r<p^k$ depends
modulo $p$ only on $x\bmod p^k$, by the binomial theorem.
For a local rational approximate by a nonnegative integer
to $k+v_p(r!)$ digits before the factorial division. Thus
the inverse is integral locally. From $v_j^{-s} f(M_j)$
to the monomial coefficients of $Q$, the only denominator
loss is at most $v_p(s!)$ digits, because $\prod_i e_i!$
divides $s!$.

To recover $f(T)$, put $Y=TW^{-1},\ y=Y_{00},\
U=Y-yI$. Each monomial coefficient $q_e$ of $Q$
contributes
$$
          q_e p^{-a|e|} y^{s-|e|}\prod_i U_i^{e_i}.
$$
This is a polynomial identity by homogenization. It applies
even at $y=0$ and to rank-deficient tables. In particular
there is no inverse of a target entry. The total loss per
batch is bounded by $as+v_p(s!)$.

Multiply the interpolation functionals across batches and
stream the corresponding oracle calls. The total loss is at
most $3n(a+1/(p-1))$. Hence for $p=2$ it is at most
$111n$, and for $p=11$ it is less than $4n$. After
loss the requested precisions leave at least $n+1$ base-$p$
digits, enough for a count in $[0,2^n]$. Explicitly, multiply
all interpolation weights by the common power of $p$ covering
the loss, add the weighted answers modulo the requested power,
then divide out this common power exactly. Extra digits used
in computing the known weights do not require oracle calls.
All matrix dimensions and bit lengths for the rational systems
are polynomial in $n$ by the minor bound. There are at most
$\binom{b+15}{15}$ choices per batch. All words have $4l$
letters, giving $N=120nl$ ordinary or all-marked copies,
and $60nl$ copies for the two-per-five signed sum.
This proves Theorems 1 and 2.

**Consequence for the running time.** Taking
$b=\lceil(\log n)^{3/5}\rceil$ for large $n$, a polynomial
space solver with exponent $O(N/(\log N)^{3/5})$ on the
ordinary queries gives exponent
$O(n\log\log n/(\log n)^{3/5})$ for the cubic count.
The same implication holds separately for the stated
coefficient tasks. A cost $O(n/(\log n)^{3/5})$ in the
exponent at input precision $O(n)$ would remove the extra
iterated logarithm except for the query cost, which can be
reduced by taking $b=\lceil(\log n)^{3/5}\log\log n\rceil$.

The previous digit bound applied at (1) gives instead
$O(n\log(2+\log\log n)/\sqrt{\log n})$ in the exponent
when this precision is below the number of copies, with the
padding term asymptotically negligible. We can always enlarge
the common length by demanding $l\ge\lceil\log_2(2+b)\rceil$.
In particular we need to treat a fraction of order
$1/\log\log n$ of the sites in that truncation, larger
asymptotically than the fraction previously covered at the
target exponent. This identifies a quantitative gap on a
family with a fixed inventory and a seven-position boundary
for its combined binary form.

## 5. A joint sum at every switch density

We now give a positive algorithmic result for the ordinary
switches. There are two different expansions here. A mark in
Theorem 2 acts on one 17-vertex copy. A **switch difference**
in this section acts on a whole ten-copy switch and compares
two real wirings. Keep the actual two orders of the $m$
switches. For a set $S$ define $\Delta_S$ by putting
$C-D$ on $S$ and $C$ elsewhere. Equivalently,
$$
       \Delta_S=\sum_{T\subseteq S}(-1)^{|T|}X(T),
$$
where $X(T)$ has $D$ on $T$ and $C$ elsewhere. For the
particular input $U$ of switches set to $D$, define
$$
      B_k(U)=2^{-6k}\sum_{\substack{S\subseteq U\\|S|=k}}\Delta_S ,
      \qquad X(U)=\sum_{k=0}^m(-64)^k B_k(U).                 \tag{3}
$$
The scale is intrinsic, as follows.

**Theorem 3.** For every nonempty $S$ of size $k$ and
every pair of cyclic orders,
$$
 \Delta_S/2^{6k}\equiv
 \begin{cases}2\bmod 4& k\text{ even},\\0\bmod 4& k\text{ odd}.
 \end{cases}                                                 \tag{4}
$$
For any $1\le h\le m+1$, **all** $B_k(U)\bmod 2^h$
can be computed together in polynomial space and time
$$
       \operatorname{poly}(m)\sum_{j=0}^{h-1}3^j\binom mj .    \tag{5}
$$
For even $m$ the unique multilinear polynomial for the
whole scalar as a function of the switch bits has degree
exactly $m$ modulo $2^{6m+2}$ and over the integers.
In particular an additive decomposition into functions each
ignoring at least one switch cannot give that scalar there.

**Proof.** Put $H=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$
and $K=H\otimes H$. Compute
$$
     W=KCK/4,\qquad L=K(C-D)K/256.
$$
Both are integral, with residues modulo 256
$$
 W=\begin{pmatrix}
 53&144&0&84\\104&153&208&40\\216&96&89&88\\108&192&176&205
 \end{pmatrix},\qquad
 L=\begin{pmatrix}
 155&145&173&66\\73&254&154&93\\25&82&30&177\\72&133&13&73
 \end{pmatrix}.
$$
These finite comparisons need only the two five-site sums
of Section 2, two matrix multiplications and the indicated
exact divisions. The conjugation cancels on every wire because
it factors over the two tracks. Thus extracting 64 at each
difference is an exact integer identity.

For the second conjugation adjoin $\omega^2+\omega+1=0$
to the rationals with odd denominators, and use
$$
        S_0=\begin{pmatrix}1&1\\-\omega&1+\omega\end{pmatrix},
        \quad S_2=S_0\otimes S_0 .
$$
Since $(1+2\omega)^2=-3$, its inverse needs only odd
denominators. Set $W'=S_2^{-1}WS_2,\ L'=S_2^{-1}LS_2$.
Substitution in the small matrices gives
$$
 W'\equiv I\pmod 4,\qquad L'\equiv\operatorname{diag}(1,0,0,1)
     \pmod 2,\qquad
 \operatorname{diag}(L')\equiv(1+2\omega,0,0,3+2\omega)\pmod4.
$$
In particular a nonconstant track has at least two transitions,
so every such word contributes zero modulo four. At positive
$k$ only the two equal constant words can contribute modulo
four, and their sum is
$(1+2\omega)^k+(-1-2\omega)^k$. This proves (4).
At $k=0$ the four constants give zero modulo four.
Since the top mixed difference is the top multilinear
coefficient up to sign, and functions missing an argument
have zero such difference, the degree assertion follows.

For higher precision form the local polynomial
$W'+z[i\in U]L'$. Its global coefficient at $z^k$
is exactly $B_k(U)$. A site with a track change contributes
an even polynomial, regardless of the choice of summand.
Enumerate fewer than $h$ sites where either track changes.
At each give the nonempty subset of colours changing, reject
odd totals along either cycle and choose the two initial bits.
Following each cyclic order determines the unique word for
these choices. Multiply its $m$ linear polynomials and add
the result coefficientwise. Each word is considered once,
and the final coefficient of $\omega$ vanishes by the
conjugation identity. This proves (5). In particular
$h=O(m/((\log m)^{3/5}\log\log m))$ fits the target
exponent on the switches for this entire normalized band.
For complete integer output the same formulas remain exact
without truncation, at the cost of summing all words.
$\square$

The degree obstruction does not exclude algorithms that sum
many contributions together. Indeed the leading part of the
obstruction is very easy to aggregate:
$B_k(U)\equiv 2\binom{|U|}k\bmod4$ for positive even $k$,
and it vanishes modulo four at every other degree. Keeping
extra digits in (5) retains the two orders through the two
propagated bit strings. Summing (3) at output precision $H$
in general requires $H-6k$ digits at layer $k$ by direct
substitution. The band addresses all densities at once but
leaves a linear number of digits at the lower layers when
$H$ is linear. It is not a partition into independently
roundable small integers.

## 6. Two checks on the scope of the compression

**Exponential distinction at one open interface.** For positive
vectors $v$, the ratio $(Cv)_1/(Cv)_0$ lies between the
minimum and maximum column ratios in these rows. The sixteen
integer comparisons $D_{1i}C_{0j}-C_{1j}D_{0i}>0$
hold for $0\le i,j<4$. Thus the corresponding interval for
$D$ is disjoint. Both matrices are invertible by Section 2.
Apply to the all-ones vector and peel a common first letter
using invertibility. All $2^l$ words of length $l$ have
distinct projective images. Even ordinary scalar closures
can distinguish any two such words using some four-switch
suffix, since the sixteen suffix matrices span the matrix
space and the trace pairing is nondegenerate. This is a
distinction bound, not a lower bound on linear representation
dimension: this one-path experiment has a four-dimensional
matrix product.

**Differences in a positive fraction of locations.** One
may also use the two letters $(C-D)C,C(C-D)$ in the odd
certificate of Section 2. The same sixteen-word test gives
rank fifteen on first differences modulo 121, all exponents
1947120. The proof of Theorem 2 therefore applies to this
signed sum, which forces half the switches to be differences.
Here a fixed difference location is part of the query, and
the alternating sum may itself be expensive to evaluate.
This is separate from the joint algorithm in Theorem 3.

## 7. Verification

From the research directory run, in order,

    python -B experiments/kernel_two_cycles.py
    python -B experiments/two_track_dense.py
    python -B experiments/two_track_band.py

The [dense certificate](../results/two_track_dense.json)
stores the transfer source hash, the switch direction masks,
prime-power matrices, and the residue checks. Its auxiliary
twenty-pattern search restricts five-site permutations to
five inversions and two changes of position parity. The
theorems use the smaller switch section. All 512 signings of
the three-by-three complete cubic incidence graph are checked
by contracting (2) after its equality constraints and comparing
with direct truth assignments. The twenty-pattern test also
checks zero-sum local interpolation weights for all eight
target tables modulo 1,000,003. These checks do not execute
the asymptotic short-word search or its Cartesian product of
queries.

The [band record](../results/two_track_band.json) compares
direct alternating differences with the two changes of basis
on 886 subsets over all 34 pairs of orders through five
switches, fixing the first cycle. It tests 166 choices of
orders and input sets at $h=2,3,5,8$, with every coefficient
checked against the direct difference array. For larger tests
with $m=10,16,25$ it runs (5) at three digits and checks
the predicted residues modulo four. The last uses four
constant words and 3,600 words with exactly two change sites.
These are finite integer checks and mathematical proofs,
outside the Lean representation-width theorem.
