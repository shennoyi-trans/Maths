# The high-change remainder alone recovers the full scalar

Use the ordinary ten-copy switch $C=AB$ of
[Two tracks](two-track-dense.md). We will use **only $C$**.
The two cyclic orders of the switches are part of the input.
The unmarked value is therefore precisely the zero layer $B_0$.
The aim is to isolate the gap left in
[Overlap window, Section 5](overlap-window.md).

Work in its second basis $W'=S_2^{-1}KCKS_2/4$, with
$\omega^2+\omega+1=0$. All denominators in this transformed
matrix are odd after the exact integer division by four.
Write $X$ for the ordinary scalar on $m$ switches.
Let $R_h$ sum just those words with at least $h$ sites
where either track changes, counting a simultaneous change once.
Use the actual entries of $W'$ without dividing out any further
powers of two. This partial sum has odd denominators and is
rational: conjugation exchanges the two columns of $S_0$,
so conjugate words are obtained by complementing both tracks.
The cutoff is invariant. Computation modulo powers of two
therefore makes sense.

**Theorem 1.** For any pair of cyclic orders, $p\ge1$, and
$g\ge1$, recover $X\bmod 2^p$ from at most
$$
                     24\cdot32(2g+1)                              \tag{1}
$$
values of $R_h\bmod 2^{p+4g+18}$ on $m+2g+3$ switches,
all of type $C$, for **any** common $1\le h\le g$.
Time outside the queries and space are polynomial in $m,g,p$.
All changes to the orders occur inside the replacement of
one site. Alternatively replace the query bound by
$24\cdot32(2g+1)^2$ when the oracle
keeps only words with at least $h$ changes **on each track**,
or with more than $h-1$ changes on at least one track.

Thus even the tail beginning at, for example, one quarter of
the sites suffices (take $g=m+4$). For smaller $g=o(m)$
the cost is an additive $4g+18$ bits with $2g+3$ new switches.
This result is a reduction between scalar problems. It does
not require a table of the excluded low layers.

## 1. Two orders and their exact cancellation

For a permutation $q$ of $d$ sites, let $M_q$ be the open
matrix of $d$ copies of $C$ with red path $0,\ldots,d-1$
and blue path $q$. Both path inputs and both final successor
bits are exposed. In particular $M_{01}=C^2$. For the two
orders on two switches put a variable $z$ on each changed
site in the transformed basis. Call the resulting degree-two
matrices $A(z),B(z)$, in the order $01,10$. Set
$$
              D(z)=A(z)-B(z),\quad
              D_0=(M_{01}-M_{10})/16 .
$$
The subscript in $D_0$ denotes a physical matrix, not evaluation
at zero. The open change of basis cancels at internal wires, so
$D(1)$ is the conjugate of $16D_0$.

**Lemma 2.** $D(0)=0$, and $D_0$ is an integer matrix
congruent modulo two to the permutation $i\mapsto3-i$.
In fact
$$
                   D(z)/16\equiv z^2 I_4\pmod2 .                \tag{2}
$$
If separate variables mark red and blue changes, the difference
is divisible by the product of both variables.

**Proof.** If red stays constant, the blue path uses the
same two-by-two transition table twice, in either order.
Every contribution with this property cancels after internal
summation. The argument exchanges red and blue as well.
This proves both support assertions, including with the
union marker since on a fixed red bit the union counts exactly
blue changes.

For the residue calculation, write
$w_{xy,uv}=W'_{x+2y,u+2v}$. The two open sums at external
bits $xy,uv$, with internal bits $a,b$, use respectively
$$
 \sum_{a,b} w_{xy,ab} w_{ab,uv},\qquad
 \sum_{a,b} w_{xb,av} w_{ay,ub}.                                \tag{3}
$$
Multiply each entry $w$ by $z$ if its subscripts are
different. Direct substitution of the small matrices of
[Two tracks, Section 5](two-track-dense.md) gives residues
$0,0,16I_4$ modulo 32 for the difference in degrees $0,1,2$.
Equivalently the two degree-one terms agree modulo 32, while
the only products of two changes surviving modulo 32 use
$00\leftrightarrow11$ twice. The two orientations supply
the two complementary diagonal pairs, with sign immaterial
at residue 16. Use (3) separately in the original basis with
$C\bmod32$ at $z=1$. The difference modulo 32 is
$$
 \begin{pmatrix}0&0&0&16\\0&0&16&0\\0&16&0&0\\16&0&0&0\end{pmatrix}.
$$
This last check is separate since the first basis change has
even determinant. $\square$

## 2. Compressing the entire signed family of substitutions

For a word of length $g$ in $A,B$, multiply the corresponding
matrices in path order, retaining the marker. A direct expansion
of $D(z)^g$ would use $2^g$ words. The following compression
uses no inverses of even elements.

**Lemma 3.** At any precision $P$ a combination of at most
$32(2g+1)$ actual words realizes $D(z)^g$ modulo $2^P$,
coefficient by coefficient. Its coefficients are ordinary
integer residues, and the words and coefficients can be found
in polynomial time and space. With two change markers replace
the bound by $32(2g+1)^2$.

**Proof.** List the two integral coordinates of every entry of
every coefficient in one vector. At step $j$ its length is
$32(2j+1)$ for the union marker. From the empty word, append
either letter to the retained words, then retain generators of
the new span over $\mathbb Z/2^P$. Right multiplication by
each letter is linear over this ring, so the retained words
still span all length-$j$ words.

For clarity, among residual nonzero entries choose a pivot of
least valuation. Every entry in its column is divisible by
that same power of two. To clear the column in another row,
divide both entries by this power using their integer lifts,
then invert the odd pivot quotient modulo $2^P$. Subtracting
the resulting multiple clears the column modulo $2^P$.
The pivot row is now set aside. The original rows at pivot
indices generate the whole span by triangularity, and there
are at most as many as coordinates. To recover coefficients
for a target in the span, use the same elimination on the
target, tracking the pivot combinations. A multiple annihilating
the leading entry kills the whole pivot row, since the pivot
had least valuation in the residual matrix. Thus choosing
any valid multiplier when clearing the target leaves it in
the span of the remaining rows. An alternative is as follows.

Track representations of **every candidate row** in terms of
the original pivot rows by reversing its elimination history.
Each discarded row reduced to zero, so it has an explicit
representation. Start with coefficient one on the identity.
Given a representation of $D(z)^{j-1}$, append $A$ with
the same coefficient and $B$ with its negative. Substitute
the recorded representations of the candidates. This gives
the next coefficients without solving any inhomogeneous
system. Matrix products and reductions have polynomially many
coordinates and polynomial bit lengths. The bivariate proof
is identical with the larger coordinate list. $\square$

## 3. Restoring the internal connection

For the 24 permutations of four switches one has the integral
span inclusion
$$
    2^{18}\operatorname{Mat}_4(\mathbb Z_{(2)})\ \subseteq\
     \sum_{q\in S_4}\mathbb Z_{(2)}M_q .                          \tag{4}
$$
Here $\mathbb Z_{(2)}$ denotes rationals with odd denominators.
One finite certificate is the list of weights for all sixteen
matrix units modulo $2^{19}$ in the
[record](../results/change_filter.json). For each matrix
unit $E$ the indicated combination is $2^{18}E$ modulo
$2^{19}$. The sixteen exact combinations divided by $2^{18}$
form a square array congruent to identity modulo two, hence
invertible over $\mathbb Z_{(2)}$. This proves (4) at all
precisions. The pivot valuations in the calculation are
$$
        0,4,6,7,9,10,11,14,14,15,15,15,15,17,18,18 .
$$

To recover $X$, remove one switch, leaving its two paths open.
In its place concatenate the path for a word of Lemma 3 and
one four-switch path $q$. Both colours use the same order
of these blocks. These are still two single cycles even if
the removed site was the only site. Use $P=p+4g+18$.
For each fixed $q$, combine the oracle answers with the
word weights. Since $D(z)^g$ starts in degree at least $g$,
the excluded part cancels **before** setting $z=1$, whatever
the rest of the network does. The outer contraction respects
the congruence because its transformed entries are integral
at two. In particular the same argument works with both
markers, since both minimum degrees are at least $g$.
In that case use the bivariate query bound of Lemma 3.

After setting the markers to one we can undo the wire basis
on the entire closed network. The inserted matrix is now
$16^g D_0^g M_q$. Apply (4) to $D_0^{-g}C$, which is
integral at two by Lemma 2. The result is $2^{4g+18}X$
modulo $2^P$. Divide the final residue by the known power
of two to recover $X\bmod 2^p$. The intermediate congruence
was used on closed scalars, so undoing the nonunimodular basis
change never requires division on an approximate open matrix.
This proves Theorem 1 with the indicated marker-specific
bounds. $\square$

## 4. A single exact change count suffices

We can make the surviving band a **single degree**. This takes a
different final combination. Write $X(z)$ for the original
closed union-marker polynomial and $X_j=[z^j]X(z)$.

**Theorem 4.** For $p\ge1$, choose any positive
$k\ge\min(m,\lfloor(p-1)/2\rfloor)$. Recover $X(1)\bmod2^p$
from at most $32(5k+1)$ queries to the single coefficient
of degree $5k$ on all-$C$ networks, **all of length
$m+14k$**. A sufficient precision is $p+110k$. Work
and space outside the oracle are polynomial in $m,k,p$.
Taking $k=m$ gives exactly one third of the sites changing.
Alternatively $k=\lceil p/2\rceil$ costs only $O(p)$ additional
sites and precision bits, irrespective of $m$.

### Two equal-length families of leading matrices

Use the ring of Eisenstein rationals integral at two, denoted
by $\mathcal O$. For $e=4,5$ and each matrix unit $E$
there is an $\mathcal O$-linear combination of paths of
**seven pairs**, of the form
$$
           L_{e,E}(z)=2^{55}z^e E+O(z^{e+1}).                  \tag{5}
$$
The order notation denotes exact absence of lower degrees.
There are no negative powers of two in the later coefficients.

Here is why a finite certificate suffices despite the requirement
that all earlier coefficients vanish exactly. Form the 128 rows
of coefficients of all length-seven words in $A(z),B(z)$.
Use columns $16j+4r+s$ for degree $j$, row $r$, column
$s$, all zero based. Over the fraction field their rank
**through degree three** is at most 24. To prove this, span
instead by words in $A,D=A-B$. The constant coefficient of
$A$ is diagonal, its linear coefficient has zero diagonal,
and the linear coefficient of $D$ is supported on the reverse
diagonal $r+s=3$ since both tracks must change. There is one
word without $D$ and seven with one. Two occurrences of $D$
start at degree two with diagonal support. In their degree-three
diagonal entries the insertion of a linear term of $A$ gives
zero. Replacing either linear $D$ by its quadratic coefficient
contributes to a diagonal only via its reverse diagonal.
For each starting state $r$ the resulting diagonal coefficient
is therefore the degree-two coefficient times
$$
 \frac{[z^2]D_{r,3-r}}{[z]D_{r,3-r}}+
 \frac{[z^2]D_{3-r,r}}{[z]D_{3-r,r}} .
$$
The denominators have valuations $6,8,8,6$ in row order
by (3). Three occurrences start in degree three on the reverse
diagonal, and four or more contribute nothing. Thus all words
with at least two occurrences together use at most four diagonal
and twelve other directions. This proves $1+7+4+12=24$.

The [56-row certificate](../results/change_leading.json) gives
the chosen words and columns. The first 24 columns lie below
64 and the last 32 are all of degrees four and five. The
square matrix on these rows and columns has largest Smith
valuation 55. To verify, multiply (3) along each word modulo
$2^{128}$, truncating after degree five. At each step choose
an entry of least valuation in the remaining square, interchange
rows and columns to move it to the first position, then clear
its column below it as in Lemma 3. A unit $a+b\omega$ has
inverse $((a-b)-b\omega)/(a^2-ab+b^2)$. The pivot valuations
are recorded in order. All are below 128. This computes the
Smith valuations since the pivot divides its entire row and
the row can now be cleared without changing the remaining square.
The same elimination lifts to the local ring, or use the lifting
argument of (4) with 55 in place of 18. Thus all 24 early
columns are independent and span every earlier column on these
rows. Prescribing zero on them kills all degrees below four.
Prescribe $2^{55} E$ at the chosen degree and zero at the
other one. This proves (5).

### Multiplication and exact precision

For $4k\le j\le5k$ and any matrix unit $E$, concatenate
$k$ paths from (5), using $j-4k$ of degree five and the rest
of degree four. Choose the units along a chain with product $E$.
The resulting combination $G_{j,E}$ starts with
$2^{55k}z^j E$. Its degree $j+t$ coefficient has valuation
at least $55(k-t)$ for $0\le t\le k$, since at most $t$
factors can have departed from their leading terms. Consequently
$$
  2^{-55k}z^{-j}G_{j,E}(2^{55}z)\,2^{-55j}
          \in E+z\operatorname{Mat}_4(\mathcal O[z]).
$$
In original coordinates the same estimate lets us synthesize
any target integral matrix polynomial supported on degrees
$4k,\ldots,5k$ through degree $5k$, after scaling it by
$2^{110k}$. Indeed clear the residual at degree $4k+s$
in increasing order. Its valuation is at least $110k-55s$
by induction, so the required multipliers on $G_{4k+s,E}$
have valuation at least $55(k-s)$. A correction at offset
$t$ later has valuation at least $110k-55(s+t)$, proving
the induction. This accounts for all carries with one linear
loss. All coefficients can be computed by exact rational
arithmetic in the quadratic field. The fixed blocks have a
common constant denominator. Products of $k$ such blocks
and the $k+1$ elimination steps use polynomial bit lengths,
by multiplying common denominators and using the product and
sum bounds at each step.

Take the target $I_4\sum_{j=4k}^{5k} z^j$. Insert the
resulting path on the two incoming wires of any one switch,
keeping that switch. Both cycles remain single. An identity
matrix at the insertion transmits the two incoming bits
separately. Thus the requested coefficient after combination is
$$
                    2^{110k}\sum_{i=0}^k X_i
        \equiv      2^{110k} X(1)\pmod {2^{p+110k}} .           \tag{6}
$$
Indeed each change contributes at least two binary digits by
$W'\equiv I\bmod4$. The omitted degrees either exceed the
length or satisfy $2i\ge p$.

To implement the combination, generate the span of all words
in $A,B$ of length $7k$, truncating after degree $5k$
at every step, modulo $2^{p+110k}$. Use Lemma 3 with both
ordinary coordinates and include each word multiplied by
$\omega$ when forming the initial span (start with $I,\omega I$).
Carry this scalar tag through the extensions. There are at most
$32(5k+1)$ retained generators. Solve for the **scaled target
itself** in this span. Its membership was proved above. Only
actual word queries are needed, since a scalar tag is applied
outside. Combine the oracle residues and divide (6) exactly.
This proves Theorem 4. $\square$

## 5. Complete cubic counts with a single local table

**Corollary 5.** Take $n$ ternary clauses on $n$ variables,
with distinct variables per clause, three occurrences per
variable, and any signs. For $2\le b\le n$, the full count
reduces deterministically to $2^{O(n\log(2+b)/b)}$ queries
of the same length $m=O(n\log(2+b))$, with polynomial
overhead per query and polynomial space apart from the oracle.
Use only the switch $C$. The following three oracles suffice
separately.

* Ordinary $X$ at precision $p=58n+1$.
* The high-change remainder of Theorem 1 at its stated length
  and precision, for any fixed polynomially bounded $g$
  and $h\le g$. Here $m$ is the length before insertion.
* **Only the coefficient with exactly one third of sites changing**,
  at length $15m$ and precision $58n+1+110m$.
  Alternatively take $k=\lceil p/2\rceil$ in Theorem 4
  to use precision $O(n)$ at length $m+14k$ and degree $5k$.

In the last two cases count lengths after insertion as indicated.
For $g=O(m)$ all three alternatives keep the same asymptotic
size. Between queries, red order stays fixed and blue order
can change **inside** fixed consecutive blocks on the two paths.
This differs from the fixed orders on the original switch alphabet
in Two tracks. No bound on inversion number is imposed here.

**Proof.** Use the 24 open matrices $M_q$ of length four from
(4), in lexicographic order. Every matrix reduces to identity
modulo four by the finite calculation. For each noninitial
matrix take its ratio on the right by the first. Apply the
pivot and squaring algorithm of [Two tracks, Section 2.1](two-track-dense.md)
to this list modulo $2^{19}$, with no extra conjugates.
The fifteen masks at level 18, in hexadecimal, are
$$
 1,2,4,9,1e,2d,66,ed,1fe,330,4c8,924,19e6,3edf,6305 .
$$
In particular the ratio group contains every first direction at
level 18. This multiplicative certificate is needed separately
from the linear span (4). Squaring lifts each direction through
all higher levels. The argument of [Two tracks, Sections 3–4](two-track-dense.md)
now applies with prime two, conductor 18, 24 generators in place
of sixteen, and four switches per generator. In detail, in the
faithful projective conjugation action the infinite ratio group
has odd denominators and Zariski closure the connected perfect
projective group by the principal congruence inclusion. Thus
[Salehi Golsefidy, Super-approximation II, Theorem 1](https://arxiv.org/pdf/1602.00409#page=2)
gives the symmetric ratio gap. For the uniform positive walk
$D_{\rm walk}$, its product with its adjoint averages the
ordered ratios, so the norm away from the congruence-coset
constants contracts geometrically. On the fixed finite quotient
the minimum positive mass stays bounded below by a constant
as in the same proof. Hence the required grid is attained at
common positive length $O(\log(2+b))$. Enumerating words up to
that length is polynomial in $b$.

Use the eight occurrence tables of Two tracks, equation (2).
The homogeneous interpolations at the $3n$ sites lose at most
$18s+v_2(s!)\le19s$ per batch of size $s$ by the integral
binomial evaluation argument there. The total loss is at most
$57n$, leaving $n+1$ bits, enough for the exact count.
Each batch has at most $\binom{b+15}{15}$ choices, and the
number of batches is $O(n/b+1)$. This proves the first claim.
The other two follow by composition, with the polynomial number
of additional queries absorbed into the stated bound. $\square$

For example, with $b=\lceil(\log n)^{3/5}\rceil$, a
polynomial-space $2^{O(N/(\log N)^{3/5})}$-time algorithm
for just the one-third coefficient on $N$ switches at the
specified precision implies a full cubic counting algorithm
with exponent $O(n\log\log n/(\log n)^{3/5})$.
The algorithmic question now includes an exact, fixed-density
target with a single local matrix and no switch-choice parameter.

## 6. What can still be computed cheaply

The powers $D(z)^g$ are themselves short to calculate as
open polynomials. The two entries of $D(z)/16$ by degree
have the finer form
$$
             D(z)/16 = z^2 S + 4 z R,\qquad
               S\equiv I_4\bmod 2,\quad R\in\operatorname{Mat}_4(\mathcal O).
$$
This follows from (3) and the degree-one valuations used in
Section 4. In the product, a deficit $a$ from degree $2g$
costs at least $2a$ additional bits even without any
commutation. In particular modulo $2^{4g+p}$ it suffices
to retain the top $\lceil p/2\rceil$ coefficients of the
combined path. Summing red and blue locally before multiplying
the blocks is essential for this bound.

There is also a precise reason the isolated coefficient can
retain the complete input. The construction (6) has a path of
length $14k$ meeting the rest on just four binary wires.
On the **individual** queries one can sum the inserted path
by retaining a four-by-four polynomial, then the remaining
calculation is a linear functional of the open coefficients
on the original network. The cancellation above compresses
the path and the number of queries, but leaves this exterior
functional unrestricted. A method merely removing easy paths
will therefore return to an arbitrary all-$C$ network.
The results give no general running-time lower bound. The
full-precision $3/5$ algorithm for that exterior remains open.

## 7. Reproduction

From the research directory with the kernel certificate present,
run with Python 3 and assertions enabled. The middle script uses
NumPy for candidate selection only.

    python -B experiments/change_filter.py
    python -B experiments/change_leading.py
    python -B experiments/change_replay.py

* [Pair and four-switch data](../results/change_filter.json)
  contain the two actual matrices, both marked tables, the
  24 physical matrices, the sixteen unit witnesses and the
  separate projective masks. At ten pairs, 292 nonzero word
  weights reproduce the product of differences modulo $2^{56}$
  through all degrees, compared with 1,024 formal terms.
  Direct enumeration of all signed words is tested through five pairs.
* [Leading matrices](../results/change_leading.json) stores
  the 56 words, chosen coordinates and two valuation profiles.
  The split-prime computation only chooses rows and columns.
  Binary elimination on the actual quadratic integer coordinates
  verifies the square minor. The proof of the early rank cap is
  over the fraction field, not inferred from a modular rank test.
* [Replay](../results/change_replay.json) reconstructs each of
  the 32 unit directions and checks every one of the 96 entries
  through degree five, including the forty omitted columns.
  When using just the square subsystem to obtain the local
  weights it works with 55 extra internal bits. Indeed the
  inverse matrix has denominator dividing $2^{55}$ locally,
  so this covers the loss in recovering the weights themselves.
  No additional digits are needed from a closed oracle.
  The replay then keeps the higher terms and implements the
  degree elimination for $k=m=1,\ldots,5$. It checks (6)
  to 40 output bits on all 34 pairs of cyclic orders with fixed
  red cycle and canonical blue start, against a direct count
  in the original basis. At $m=1$ it also records all 56
  separate single-degree answers and the combining weights.
  For larger $m$ the calculation uses the summed paths
  directly, without enumerating a list of full oracle calls.

These are mathematical derivations and finite arithmetic checks,
separate from the Lean verification of the representation bound.
