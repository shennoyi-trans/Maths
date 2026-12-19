# Mixed wire cycles and exact signed sums around dense patterns

We work directly at the integer evaluation $P_q(1,0)$ of
[Signed central, Section 2](signed-central.md). Its equation (4) reduces
a full CNF count to one such evaluation at linear size. We will compute
restricted sums at this point. No marked-double variable is needed.

## 1. Two local choices, one sign rule

The red order is increasing on $0,\ldots,N-1$, the blue order is $q$.
On both paths the first input and last output are zero. At a site
write $x,y$ for the inputs, $X,Y$ for the outputs. We may stay
or flip both equal inputs. Let $S$ be the set of flips and
$D=\{i:x_i\ne y_i\}$. They are disjoint. Each walk has weight
$(-1)^{\operatorname{inv}(q|_S)}$.

Close both paths through site $N$, pinning all its ports to zero.
Direct red wires forward and blue wires backward. Fix any set $T$
of turn sites, with either choice allowed at the dummy. At each site
make the following **ordered** pairs of ports.

| routing | name $2i$ | name $2i+1$ | exception |
|---|---|---|---|
| straight | $x,X$ | $Y,y$ | flip |
| turn | $x,y$ | $Y,X$ | unequal inputs |

Write $E=(S\setminus T)\cup(D\cap T)$, excluding the dummy.
Following a pair and then a directed wire gives a permutation $p$
on the names. Let $C$ be a concatenation of its directed cycles,
each with a chosen first name. Write $H_{2i}=x_i,H_{2i+1}=Y_i$
for the first bits of pairs. Use $\bar a=\lfloor a/2\rfloor$.

**Theorem 1.** For every routing, walks are in bijection with the
solutions in $E,H$ of
$$
 H_{p(a)}=H_a\oplus [\bar a\in E],\qquad
 H_{2i}\oplus H_{2i+1}=1\quad(i\in E),\qquad H_{2N}=H_{2N+1}=0 .
 \tag{1}
$$
Let $Q_C(E)$ count inversions in the word obtained by retaining
both names of each site in $E$ in the order $C$. Then the sign is
$$
 (-1)^{Q_C(E)+\sum_{i\in T}H_{2i+1}+\sum_{L\in C}H_{\mathrm{first}(L)}}.
 \tag{2}
$$
Here $L\in C$ ranges over cycles. In particular a fixed $E$ can
be summed in polynomial time. Its contribution is zero or a signed
power of two.

**Proof.** With no exception each pair is constant and the two head
bits are independent. At an exception both pairs toggle and their
heads differ. Substitution in the two rows gives exactly the legal
site transitions stated above. Wire consistency gives (1).

Regard each port as a separate letter. In every ordering keep only
the letters carrying a one. Start with the list $U$ of site blocks
$(x,X,y,Y)$ in red order. Move the red pairs first, then put the
blue pairs in blue order, still in the physical input-output orientation.
Each track pair has selected length of parity $[i\in S]$. Thus the
sorting parity is $\binom{|S|}2+\operatorname{inv}(q|_S)$.
The sorted list groups the wires in physical direction, since end
bits are zero. Permuting whole wire blocks is free as each has even
selected length.

Alternatively start at $U$ and move $X$ past $y,Y$ in every
block. The parity cost is $\sum_i X_i[i\in S]=|S|/2$, counting
rises along red. This cancels $\binom{|S|}2$ modulo two. From this
new list $(x,y,Y,X)$ the parity to physical wire order is therefore
exactly the desired inversion parity. At straight sites convert the
list to $(x,X,Y,y)$. The cost is $X[i\in S]+yY=Y\bmod 2$
on each legal transition. At turns it costs nothing. Sorting the
pair blocks to $C$ costs $Q_C(E)$ as their selected lengths
are odd precisely at exceptions. Rotate each cycle by one port to
group its wires. The cycle has even selected length by wire equality,
so rotation costs its first bit. Reversing the blue wire blocks costs
$\sum_i Y_i$, leaving only the turns in (2).

For fixed $E$, propagate XOR constraints, rejecting inconsistencies.
Each unpinned component has one free bit. The phase is affine in them.
If any coefficient is odd, the two choices cancel. Otherwise multiply
the sign at one solution by two for every free bit. $\square$

When all sites turn, $E=D$. On the identity order every walk then
has $E=\varnothing$, yet every even $S$ occurs with positive sign,
giving $2^{N-1}$ for $N\ge1$.

## 2. A first possible layer and its repeated-edge correction

Let $r$ be the number of routing cycles without a dummy name.
Call such a cycle bad if it has an even number of odd names at turn
sites. Let $B$ be this set of cycles and $b=|B|$. Write $F_e$
for the sum at $|E|=e$.

**Proposition 2.** We have $F_e=0$ for $e<b$, and
$2^{\max(0,r-e)}\mid F_e$. For an occurrence $a$ on a bad cycle
let $g_a$ be the parity of the odd turn names up to and including
$a$ on that cycle. Give each real site whose two names lie on
distinct bad cycles $u,v$ an individual edge from the even name's
cycle $u$ to the odd name's cycle $v$. Add
$(-1)^{g_{2i}+g_{2i+1}}$ to $K_{uv}$ and its negative to
$K_{vu}$, starting from zero. Then
$$
 F_b=2^{r-b}\sum_{M}(-1)^{|M|}
             \det K[B\setminus V(M),B\setminus V(M)] .          \tag{3}
$$
Sum over matchings of individual undirected edges including the
empty matching. The empty determinant is one. In particular $F_b=0$
for odd $b$.

**Proof.** Closure forces an even number of marked names per cycle.
An untouched bad cycle cancels by (2). The chord constraints in
(1) cost at most $e$ free bits after cycle propagation. This
proves both initial assertions. At equality $e=b$ each bad cycle
has two marks, all others none. The good free cycles contribute
$2^{r-b}$. On a bad cycle the two marked heads are opposite. If
the first has bit $c$, the local linear phase including rotation
is $c+g_a+g_d$ for the two marks $a,d$, since precisely the
heads strictly after $a$ through $d$ have toggled.

Orient marked chords from bit zero to bit one. Each bad vertex has
one outgoing and one incoming edge. A loop cancels by reversing
its bit choice, which changes $c$ alone in the local phase.
For the rest, reorder the selected names at each vertex into head
order zero then one. The cost $\sum c$ cancels the first part
of the linear phase. Reordering each site pair into that same head
order costs one per reversed chord relative to its even-to-odd
orientation. The permutation from the resulting edge blocks to
vertex blocks has the sign of the destination permutation. Indeed
sort the edge blocks by source for free, then permute only the
second slots. This gives exactly the skew determinant weights.
Conversely any such cover with distinct sites fixes the two marked
heads and propagates uniquely on every bad cycle.

The determinant also permits traversing a single edge in both
directions. Such a two-cycle weighs $+1$, including its permutation
sign. Forced repetitions must be vertex-disjoint. Inclusion-exclusion
over them gives (3). Odd skew determinants vanish by transposition.
The matching sum can itself be large. $\square$

For $q=(0,3,2,1,4)$ turn all real sites. There are two bad cycles
and three parallel edges with $K_{12}=3$ in one-based cycle labels.
The first layer is $9-3=6$. Concatenating $j$ copies in both
tracks gives $2j$ bad cycles and $j-1$ intervening free good
cycles. The same formula gives $2^{j-1}6^j$.

## 3. Only external exceptions have to travel

Use the same Boolean contraction bound and signed digit model as
[Loop interaction, Proposition 6](../../joint-contraction/paper/loop-interaction.md). All cost
statements below use that bound. Logs in exponents are binary.
For a routing cut long cycles into consecutive segments of capacity
$\lceil N^{3/4}\rceil$ and pack whole short cycles separately in
order by next fit. Use that order for $C$. There are
$O(N^{1/4})$ bins and cuts. A site is external if its two names
are in different bins.

**Theorem 3.** For arbitrary $T$, sum the signed contributions by
number of external exceptions through $h$, allowing every internal
exception. In polynomial space the time exponent is
$$
 O\left(\log(2+N)+
 \frac{N^{7/8}+h\log(2+N/h)}{\sqrt{\log(2+N)}}\right).          \tag{4}
$$
Use a zero entropy term at zero. Thus the $3/5$ exponent applies
through $h=O(N/((\log N)^{1/10}\log\log N))$.

**Proof.** Pass the cut wire bits. For each ordered pair of bins,
including equal bins, list sites with those owners of their even
and odd names. Guess the number selected in each list. For an
external list of size $m$ with $s$ selected sites pass a common
subset index of length $\lceil\log\binom ms\rceil$, rejecting
unused codes. Pass one head per selected site and require its
opposite at the other name. Unselected sites have no chord test.
The two equations along the cycles are local, using the index to
toggle precisely at the selected names. Internal site choices are
local. By concatenation the total bit count is
$O(\sqrt N+h\log(2+N/h))$.

For the sign, reorder the selected two-name site blocks by ordered
bin pair and then site, at even cost. Stably sort individual names
by bin. For cell $u=(i,j)$ with count $s_u$ the internal cost is
$s_u[i>j]+\binom{s_u}2[i\ne j]$. For cells $u<v$ add
$s_us_v\sum_{\alpha,\beta=1}^2[u_\alpha>v_\beta]$.
Each bin now knows its incoming order and can charge the inversion
parity to its order in $C$. The other two terms of (2) are local.

Sum signed local tables by enumeration and select signed binary
digits, restoring weights outside the Boolean count as in
[Overlap window, Section 3](overlap-window.md). All integer lengths
are polynomial by bounding before cancellation. Guesses and digits
cost $O(\sqrt N\log(2+N))$ in the exponent. Bin degrees and local
enumeration exponents are $O(N^{3/4}\log(2+N))$, within the
$9/10$ power of the padded numerator of (4) for large $N$.
Stream the choices. $\square$

## 4. Arbitrarily dense references

**Theorem 4.** Fix any routing and any set $R$ of real sites, even
an infeasible exception set. One can compute every signed sum at
$|E\triangle R|=d$ for $0\le d\le h$ in polynomial space with
time exponent
$$
 O\left(\log(2+N)+
 \frac{N^{7/8}+(h+1)\log^2(2+N/(h+1))}{\sqrt{\log(2+N)}}\right). \tag{5}
$$
In particular this reaches $3/5$ through
$h=O(N/((\log N)^{1/10}(\log\log N)^2))$, uniformly in $|R|$.
The same cost allows counting by the numbers of deletions and
insertions separately.

**Proof.** Use a fixed $d$ and write $F=E\triangle R$. Make a
bounded degree signed graph on the names. Every cycle edge out of
$a$ prefers XOR $[\bar a\in R]$, and every chord in $R$
prefers XOR one. Keep edge identities even for parallel occurrences.
Enforce toggles along the cycles according to $R\triangle F$ and
check the added chords $F\setminus R$ directly. Thus exactly
$2d$ cycle preferences fail. If all retained chords pass, at most
$d$ deleted chords can violate their preference. Apply the exact
test for at most $k=3d$ signed violations from
[Multiscale filter, Lemmas 1, 2 and 5](../../joint-contraction/paper/multiscale-filter.md).

For precision about that test, take a spanning forest containing
all but one edge of each routing cycle, extending the paths with
reference chords. Test at most $k$ forest violations directly.
For the graph reduction only, gauge each tree by its preferred
offsets and XOR all its bits with its resulting root bit. This
preserves the transformed edge tests and makes every root zero.
Connect the roots in a chain with equality preferences. The chain
gives a fixed tree for the depth-first interval construction even
for disconnected graphs. It adds no violations and no edges to
the physical tests. The tree traversal sees at most $2k$ changes
after gauging. The gauge needs no communication because the nested
edge lists depend only on the fixed offsets and the graph.
All sampled predicates are evaluated on physical bits.

In detail, use the signed two-sheet construction of Lemma 5 with
$D=256$, giving nested edge sets $G_i$ starting with the
whole graph and at least halving until size at most $64(k+1)$.
If the next set has at most $k$ violations, the current one
has at most $17Dk$. Test the last list literally. On each earlier
list sum, over subsets of at most $17Dk$ failed edges, the weight
$\sum_{a=0}^{\min(k,j)}(-1)^{j-a}\binom ja$ for subset size $j$.
This implements the threshold by binomial inversion within range.
On a failing assignment passing the last list, the last failed
threshold is within range and supplies a zero. Thus the product
is exact even on points outside the smaller lists' promised ranges.

On passing the test at most $d$ reference chords fail. Write
$\delta_i=[H_{2i}=H_{2i+1}]$. Multiply by
$$
   \sum_{A\subseteq R,\ |A|\le d}(-1)^{|A|}
               \prod_{i\in A}\delta_i [i\notin F] .             \tag{6}
$$
This is the full expansion of the test that all retained chords
pass, because higher terms vanish. Off the tested range the preceding
filter kills the product. Thus no dense list of chord colours crosses
bins. This argument uses ordinary integer sums.

There is one extra sign issue. Fix the starts and order of the cycles
once. As a Boolean polynomial $Q_C$ has degree at most two, by
charging inversions to pairs of names. Therefore
$$
 Q_C(E)=Q_C(R)+Q_C(F)+
 \sum_{i\in F}\big(Q_C(R\triangle\{i\})+Q_C(R)+Q_C(\{i\})\big)
 \pmod 2 .                                                       \tag{7}
$$
The coefficients are computed before the sum. Use Theorem 3's
sorting rule only on $F$. The lists $F$ and $R$ separately
need not close on the cycles. Reordering cycles in just one of
the three terms can change the answer.

For the implementation, form connected tree bins of size
$O(N^{3/4})$ by removing a subtree when its remaining size reaches
the threshold in bottom-up order. Bounded degree gives $O(N^{1/4})$
bins and tree cuts. Every split cycle loses a tree edge across a
bin boundary, so even the closing edges need only $O(N^{1/4})$
extra wires. Use path order from the deleted closing edge. The
intersection of a tree bin with each path is an interval. Place
whole unsplit cycles together by bin in $C$, after the split
cycles. There are $O(N^{1/4})$ runs of bins in this word, counting
the whole cycles of each bin as one run. Use **run pairs** for the
stable sort in (7), even when a bin contains multiple runs.
Local inversions are then within runs. The sparse $F$ index is
shared at both names, with the head bit on inserted chords.
Check deleted flags in (6) at the selected sites. The two linear
terms of (2) still use the actual heads.

The remaining lists use bin-pair subset indices and actual endpoint
bits on requested edges, separately for (6) and each filter level.
Use direct bits on the coarsest list. At level $i$ the cost is
$O(\sqrt N+(d+1)\log(2+|G_i|/(d+1)))$ wires by concatenation,
as in [Multiscale filter, Theorem 3](../../joint-contraction/paper/multiscale-filter.md).
There are $O(\log(2+N/(d+1)))$ levels. The lists for $F,A$
fit this estimate at the first scale. Counts, degrees, threshold
tests and signed digit choices have total guessing exponent
$O(\sqrt N\log^2(2+N))$. Degree and local work exponent per bin
are $O(N^{3/4}\log^2(2+N))$ by bounded occurrence per level.
All signed coefficients have polynomial bit length by counting
before cancellation. The padded contraction in Theorem 3 now
gives (5), streaming the polynomially many $d$'s. Replacing
$d+1$ by $h+1$ costs a constant factor since
$\log^2(a)/a$ is bounded for $a\ge1$. $\square$

## 5. Why a library of narrow balls can miss the total

**Proposition 5.** Set $N=2j$ and interchange every consecutive
pair in blue, keeping the pairs in red order. There are
$(3^j+(-1)^j)/2$ walks, all positive. For any fixed routing and
any reference, the ball of radius $h$ contains at most
$2^j\sum_{d=0}^h\binom{2j}d$ walks. Even allowing a separate
routing per ball, covering all walks for $h=o(N)$ needs at least
$2^{(\log_2(3/2))j-o(j)}$ balls.

**Proof.** Each pair begins on aligned inputs. It either stays twice,
or flips at one of the two sites with a mismatch at the other.
Two flips are impossible, since the two first inputs would make
the inputs at either flip unequal. Each single flip changes the
common output colour. Thus an even number of pairs must flip, giving
the count. There is no inversion between distinct blocks. Within
one block the two single-flip choices give complementary exception
masks under **every** routing, while the double stay gives zero.
For a prescribed mask at most two of the three choices remain.
Multiply these bounds and use the binomial ball volume, whose
logarithm is $o(j)$ for $h=o(j)$. $\square$

This concerns a union of explicitly covered walks. The same example
sums by a two-state transfer, suggesting that aggregating several
local masks at once is important. Theorem 3 also allows unrestricted
internal choices. The full $3/5$ exponent for arbitrary orders
remains open.

## 6. Reproduction and scope

Run from the research directory with assertions enabled.

    python -B experiments/disagreement_cycles.py
    python -B experiments/mixed_routing.py
    python -B experiments/routing_balls.py

* [All turns](../results/disagreement_cycles.json) checks 5,913
  permutations through length seven, 695,482 masks and 98,019
  walks. Of 58,858 nonempty groups, 3,225 cancel exactly.
* [Mixed routings](../results/mixed_routing.json) checks all 8,564
  routings including dummy choices through length five, all 258,888
  mask tests, 700 seeded larger examples and the repeated-edge
  correction up to three copies of the five-site example.
* [Reference balls](../results/routing_balls.json) checks 1,746
  windows through length six. After the cycle and inserted-chord
  checks, 13,539 candidates fail the exact violation threshold,
  6,375 more cancel in (6), and 17,790 survive. The replay tests
  the threshold literally, (6) by cardinality, and (7) by split
  inversion counts. It compares with direct walks at every distance.
  The coverage family is checked through seven pairs and its
  per-mask bound for all routings through four pairs.

These are mathematical arguments plus finite checks. The tests do
not run the asymptotic Boolean solver or mechanize the results in Lean.
