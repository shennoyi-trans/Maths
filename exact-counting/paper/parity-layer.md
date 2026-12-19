# A single bit of the one-third change coefficient encodes CNF parity

Continue with the identical switch $C$ and the actual second basis $W'$
of [Change filter, Section 1](change-filter.md). On two cyclic orders
of $N$ sites let $X_d$ be the contribution of exactly $d$ sites
where at least one track changes. This is the **union** marker.
Congruences for rational numbers with odd denominators are local at two.
The complement symmetry of the two tracks gives rational coefficients.

**Theorem 1.** Given a CNF formula with $n$ variables, $r$ clauses
and $s$ literal occurrences, put
$$
             m=10(1+n+r)+26s .
$$
In linear time on a word RAM construct two cyclic orders on $N<5m+408$
identical switches, $6\mid N$. With $d=N/3$,
$$
             X_d \equiv 2^{2d+1}\#\mathrm{SAT}(\Phi)
                      \pmod {2^{2d+2}} .                         \tag{1}
$$
Equivalently the parity of the number of size-$d$ subsets on which
the two restricted cyclic orders induce the same alternating bipartition
equals the parity of the formula's solution count. Both formulations use
one instance. The latter requires no weights or high-precision input.

For three occurrences per variable and three distinct variables per
clause, $m=98n+10$. A polynomial-space algorithm for this one bit
with exponent $O(N/(\log N)^{3/5})$ would give the same exponent
in $n$ for parity on this family, without a logarithmic interpolation
overhead. This addresses parity. For the different reduction to recover
the *complete* count using many digits see [Change filter](change-filter.md).

## 1. The first possible bit

Rows and columns use red plus twice blue. Leave diagonal entries of
$W'$ unchanged and divide all other entries by four. Substitution
in [Two tracks, Section 5](two-track-dense.md) gives, modulo four,
$$
 \begin{pmatrix}
 1&0&0&2+3\omega\\0&1&0&0\\0&0&1&0\\3+\omega&0&0&1
 \end{pmatrix},\qquad \omega^2+\omega+1=0 .
$$
For a direct check the entries before division modulo 16 are the rows
$(5+8\omega,0,0,8+12\omega),(0,9,0,0),(0,0,9,0),
(12+4\omega,0,0,13+8\omega)$.
The two off-diagonal weights after division have product 3 modulo four.
On a closed walk the two directions of the simultaneous flip occur
equally often, by following just the red track.

For a nonempty chosen set of sites both tracks must alternate there,
with equal incoming bits at each chosen site. This is possible precisely
for even size and agreement of the two unordered alternating bipartitions.
There are then two walks, exchanged by complementation. Each contributes
the same odd residue, giving two modulo four. In linearized orders the
criterion is that the two ranks of each chosen point have constant
parity difference across the set. Rotating either order preserves this
test.

Work henceforth over $\mathbb F_2[z]$. The local table is $I+zF$,
where $F$ exchanges $00,11$ and annihilates the two unequal states.
Fix the red bit on **one external wire** to zero and call the resulting
closed polynomial $P(z)$. Its degree is at most the size of the graph,
and its odd coefficients vanish. Every complementary pair contributes
once to the pinned count, irrespective of the chosen wire. Consequently
for $d>0$
$$
                X_d/4^d\equiv 2[z^d]P(z)\pmod4 .                 \tag{2}
$$
This argument pairs integer walks before reducing the pinned sum.
Dividing a trace computed in characteristic two by two would lose the bit.

## 2. Short open paths

Write $(a,b,c)$ for the table with equal-state diagonal $a$,
unequal-state diagonal $b$, and equal-state flip $c$.
Read a binary string from left to right. Always append a site to the
red path. Append it to blue on 0 and prepend it to blue on 1. Start at
$(1,1,0)$. The two updates are
$$
       (a+zc,b,c+za),\qquad (a,b+zc,c+zb).                     \tag{3}
$$
The first is ordinary composition. Reversing the blue input and output
on both factors moves the flip to the unequal pair, where ordinary
composition gives the second rule after undoing the reversal.

Let $t$ be the class of the indeterminate in
$\mathbb F_8=\mathbb F_2[t]/(t^3+t^2+1)$, using the same symbol
for its residue. The cubic has no binary root and $t$ has order seven.
For $z=t$, (3) gives the following short paths, with all scalar factors
included.

| string | $(a,b,c)$ |
|---|---|
| 1111110111 | $(1,0,1)$ |
| 11 | $(1,t^3,0)$ |
| 10 | $(t^3,1,0)$ |
| 1111 | $(1,t^6,0)$ |
| 1000 | $(t^6,1,0)$ |
| 1100 | $(t^3,t^3,0)$ |

The first path is a turn. It identifies its two incoming bits and
independently identifies its two outgoing bits. A diagonal path transmits
each bit and charges the indicated weight for agreement or disagreement.

## 3. Wiring and the formula

Create one spin for the reference, one per variable, one per clause
and one auxiliary spin per occurrence. Put one turn per spin in **the
same cyclic order** on each track. Spin $i$ occupies both intervals
from turn $i$ to the following turn. A diagonal path for an interaction
$(i,j)$ is placed on the red interval of $i$ and the blue interval
of $j$. Concatenate paths in any fixed order within each interval.
This realizes all interactions including repetitions without duplicating
any site. Pin the red output of the reference turn to zero. Once the
spins are specified, all inter-path states are forced. The open tables
already sum internal states. This verifies the spin interpretation even
for empty intervals.

For an occurrence let $x$ be the variable spin, $y$ the clause bit,
$h$ the auxiliary bit and $u$ the truth bit of the literal. Thus
the Boolean value represented by the spin is $1-x$.
We have $u=1-x$ for positive occurrences and $u=x$ otherwise.
Use these paths.

| endpoints | positive | negative |
|---|---|---|
| auxiliary, variable | 10 | 11 |
| auxiliary, clause | 11 | 11 |
| auxiliary, reference | 1111 | 1111 |
| variable, reference | 1111 | 1000 |
| clause, reference | 1000 | 1000 |

These use 16 sites. Put $k=u+y$ in ordinary integers.
For either literal sign the first path costs $t^{3[h\ne u]}$.
The last two together cost $t^{12+u+y}$, since $t^7=1$.
After removing $t^{12}$, the sum over $h$ is
$$
                  t^{4k}+t^{12-2k}
          =\begin{cases}t&k=0,1,\\0&k=2.\end{cases}
$$
Thus $y=1$ is allowed precisely when all literals of the clause
are false. Summing over $y$ cancels those assignments, including
for an empty clause. Variable spins and Boolean assignments correspond
bijectively. The pinned polynomial $P_0$ of the resulting $m$ sites
satisfies $P_0(t)=t^{13s}\#\mathrm{SAT}(\Phi)$ in the field.

## 4. One prescribed degree using one permutation

Use a separate eight-site path with red order $0,\ldots,7$ and blue
order $1,2,6,5,3,7,0,4$. Over the integers in the pure flip model
its three entries are
$$
 \begin{split}
 a&=1+16z^2+11z^4+z^6,\\
 b&=1+12z^2+11z^4+3z^6,\\
 c&=8z+18z^3+4z^5.
 \end{split}
$$
For a finite verification take each of 256 subsets as the flips.
Starting from a given input, read each path toggling its bit on the
subset. Accept if the two pre-toggle bits agree at every selected site.
Count by output and size. This gives the displayed entries and zeros
elsewhere. Modulo two this *single* path gives $D(z)I$ with
$D=1+z^4+z^6$.

Choose the least power of two $L$ with $4L\ge m+84$. Insert a common
suffix of $h$ phase paths 1100 and $L-1$ eight-site paths on a pair
of wires immediately before the reference turn. This leaves the pinned
wire outside the insertion. Set
$$
        N=m+4h+8(L-1),\qquad d=N/3 .
$$
Choose $0\le h\le20$ such that $6\mid N$ and
$1-d+13s+3h=0\bmod7$. The first test fixes the residue of $h$
modulo three. Increasing $h$ by three changes the second expression
by five, giving exactly one choice. We have
$m+4h\le 4L-4$, so $m+4h\le d<4L$, and $N<5m+408$.

Call the pinned polynomial with just the phase paths inserted $P$.
Then $P(t)=t^{3h}P_0(t)$ and every exponent in $P$ is even.
The complete polynomial is $P D^{L-1}$. In characteristic two
$D^L=1+z^{4L}+z^{6L}$, so through degree $d$ the factor
$D^{L-1}$ agrees with the formal series $1/D$.
Writing ${\rm Tr}(x)=x+x^2+x^4$, we have for $j\ge0$
$$
           [z^{2j}]D^{-1}={\rm Tr}(t^{1-2j}).
$$
Indeed the series in $z^2$ repeats the seven coefficients
$1,0,1,1,1,0,0$, as multiplication by $1+z^4+z^6$ verifies.
The trace gives that same list by the cubic relation. Therefore
$$
 [z^d]P D^{L-1}={\rm Tr}(t^{1-d}P(t))
             ={\rm Tr}(1)\,(\#\mathrm{SAT}(\Phi)\bmod2).
$$
Here the upper degree bound on $P$ prevents a missing high tail,
and ${\rm Tr}(1)=1$. Equation (2) finishes the proof. All lists
are constructed by concatenation in linear total size. $\square$

## 5. What this says about compression

Even the lowest surviving digit with the degree specified retains the
parity of the entire formula. The long suffix only multiplies by a
scalar. The two arbitrary orders of the short interaction paths still
carry the dependencies between variables and clauses. Eliminating the
suffix locally is cheap. Evaluating the remaining pinned network at
one field element includes the parity problem by Section 3 alone.
This is a reduction, not an algorithmic time lower bound.

For the reverse parity reduction one can use a Boolean variable for
membership and two incoming bits per site. Pin one red bit, impose the
two toggle equations and require agreement on selected sites. Enforce
the specified weight by a balanced tree of binary adders. At level
$i$ the total number of full adders is $O(iN/2^i)$ after padding
to the next power of two. Encode each constant-size gate by excluding
every invalid tuple with a clause. All added gate values are forced,
and the pinned track assignment is unique on any accepted nonempty
subset. This gives linear size and preserves parity for unrestricted
CNF in both directions.

## 6. Reproduction and limits

Run from the research directory with assertions enabled.

    python -B experiments/parity_layer.py

The [program](../experiments/parity_layer.py) writes the
[certificate](../results/parity_layer.json) including source hashes,
actual permutations (red is the identity order), open integer tables
and binary polynomials in hexadecimal with bit $j$ for degree $j$.
For field elements the binary basis is $1,X,X^2$ with
$X^3+X+1=0$ and $t=1+X$.

* All 154 cyclic blue orders with fixed start and lengths one to six
  compare direct four-state enumeration using normalized actual
  residues, pure pinned counts and the rank-parity test in every degree.
* 2,100 pairs of even sizes and field phases check the full padding
  product directly against all required trace coefficients.
* Six examples decode the actual cyclic wiring, identify its boundary
  bits after evaluating turns and check every Boolean assignment.
  Separately the program computes the full pinned polynomial over the
  binary field without the trace formula. Before evaluation the turn
  need not be perfect. Track disagreement is invariant across each
  turn, so the computation includes both the equal sector and the
  unique pinned unequal walk. The polynomial check uses the proved
  block structure. It does not enumerate all individual switch states
  of the largest graphs.

These are finite checks and a mathematical proof, outside the Lean
project on representation width.
