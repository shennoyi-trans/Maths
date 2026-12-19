# Half-turn wiring under every Hamiltonian cycle

[中文说明](half-turn-zh.md) · [Exact checks](../experiments/half_turn.py) · [Records](../results/half_turn.json)

The even half-turn example in [the folding experiment](../results/folded_chords.json)
has two useful features. Its full scalar is a short sum of powers. Its crossing
rank stays large even when one may change both the Hamiltonian cycle and the
entire binary diagonal. We prove both statements here. The count concerns
labelled units at each source. The rank concerns the graph with one edge
per route, independent of the load.

## 1. Model and claims

Fix an integer $m\ge2$. Use sources $u_i$ and targets $v_i$, indexed modulo
$2m$. Join $u_i$ to $v_i,v_{i+m},v_{i+1}$. These are three distinct targets.
The edges of shifts zero and one already form a spanning cycle. Denote this
simple cubic bipartite graph by $G_m$. Write $N_h$ for the number of assignments
of $h$ distinct units from each source to its neighbours, with exactly $h$
arrivals at every target. A target has no ordering of its arrivals. Each route
can be used more than once.

**Theorem 1.** For every positive integer $h$,
$$
N_h=\sum_{s=0}^{2h}\lambda_s^m,\qquad
\lambda_s=\sum_{a=\max(0,s-h)}^{\min(h,s)}
\binom h a\binom h{s-a}\binom{2h-s}{h-a}.
$$

In particular
$$
N_1=2^{m+1}+1,\qquad N_2=6^m+12^m+10^m+4^m+1 .
$$

Thus all these graphs have odd permanent. The double count needs only five
powers, even at full precision.

For each undirected Hamiltonian cycle $C$ of $G_m$, the unused edges form a
perfect matching. Draw them as chords in the cyclic order of $C$. Let $A_C$ be
the symmetric zero-diagonal binary matrix recording alternation of chord ends.
Set $\rho(C)=\min_d\operatorname{rank}_{\mathbb F_2}(A_C+\operatorname{diag}d)$,
where the minimum runs over all $2^{2m}$ diagonals.

**Theorem 2.** There are exactly $2^m+2^{m-1}$ undirected Hamiltonian cycles.
Their completed ranks are given by the table below. A boundary is the pair of
forward routes from one block to its successor, as defined in Section 2.

| Cycle edges per boundary | Number of cycles | $\rho(C)$ |
| --- | ---: | ---: |
| 1 | $2^m$ | $m$ |
| 2 | $2^{m-1}$ | $m-(m\bmod 2)$ |

In particular the minimum over all cycles and all diagonals is
$2\lfloor m/2\rfloor$. This gives a linear obstruction to the small-rank
condition of [the diagonal correction](chord-cancellation.md#13-a-free-diagonal-in-the-crossing-matrix)
on graphs with an elementary count. The condition is specific to that
correction. It supplies no general time lower bound.

## 2. Conserved load and the closed form

Block $i$, for $0\le i<m$, contains the two sources and two targets with
indices $i,i+m$. Its four internal edges form $K_{2,2}$. The remaining edges
are the two forward edges of shift one from its sources to the next block's
targets. They preserve the two lanes except at the wrap, where they exchange
lanes. For $m=2$ the two boundaries between the same blocks use distinct edges.

Each block supplies and receives $2h$ units. Cancelling internal deliveries
shows that the total arriving on the previous boundary equals the total
sent on the next. Fix this common value $s$. Let $a,s-a$ arrive at the two
targets and let $b,s-b$ depart from the two sources. Both $a$ and $b$ range
from $\max(0,s-h)$ to $\min(h,s)$. Choose the departing units at each source.
The remaining $2h-s$ units can all reach either local target, so choose which
$h-a$ go to the first one. The number of completions is
$$
T_s(a,b)=\binom{2h-s}{h-a}\binom h b\binom h{s-b}.
$$
There is no additional permutation of arrivals. Each assignment fixes every
boundary state uniquely. With a fixed starting block the cyclic sum is
$\operatorname{tr}(T_s^m P)$, where $P$ exchanges $a$ with $s-a$. The last
two binomial factors are symmetric under $b\mapsto s-b$, so $T_sP=T_s$.
This accounts for the wrap even for unequal lane loads.

Write $T_s=uv^\mathsf{T}$ using its displayed factors. Then
$\operatorname{tr}(T_s^m)=(v^\mathsf{T}u)^m=\lambda_s^m$. For $h=1$ the
three values in order are $2,2,1$. For $h=2$ the five values are
$6,12,10,4,1$. Summing proves Theorem 1.

## 3. Classifying cycles without choosing a preferred order

For a spanning cycle let $t_i$ count its forward edges from block $i$ and
let $e_i$ count its internal edges there. Summing degrees at the two sources
and then at the two targets gives
$$
4=e_i+t_i=e_i+t_{i-1}.
$$
Thus all $t_i$ have the same value $t$. The value zero disconnects the
blocks, so only the following two cases occur.

**One forward edge.** Each boundary independently selects one of its two
edges. Inside each block the incoming target and the outgoing source already
have one cycle edge each. Their mutual edge must be omitted, leaving the
unique spanning path from that target to that source in the square. These
paths concatenate to a single cycle for every selection. This gives $2^m$
distinct edge sets.

**Two forward edges.** Each square contributes one of its two internal perfect
matchings. Traverse in the direction of the forward edges. One lap permutes
the two lanes by the product of the chosen matchings and the seam exchange.
A transposition gives a single spanning cycle. The identity gives two cycles.
Flipping one specified matching toggles these alternatives, so precisely
$2^{m-1}$ edge sets qualify. No division by starting point or orientation is
needed in either count.

## 4. Rank for two forward edges

Number lanes by the order in which the Hamiltonian traversal visits each
block. It makes two laps. In block $i$ the traversal sees target then source
on each lap. The two unused internal edges join the first target to the
second source and the first source to the second target. These two chords
nest. Every chord of another block crosses both, since the block order is the
same on the two laps.

Order the chords by taking one per block and then their partners in the
same order. With $J$ the all-ones matrix of size $m$ and $D=J+I$ over
$\mathbb F_2$, the four blocks of $A_C$ all equal $D$. A diagonal change
leaves the top-right block intact. The zero diagonal already attains rank
$\operatorname{rank}D$. The equation $Dx=0$ says that each coordinate of
$x$ equals the sum of its coordinates. Thus the kernel has dimension one for
odd $m$ and zero for even $m$. This proves the second row of the table.

## 5. Rank for one forward edge

Orient the cycle along the successive block paths. Each block has four
consecutive vertices in the order
$$
\text{incoming target},\quad \text{other source},\quad
\text{other target},\quad \text{outgoing source}.
$$
The internal chord $a_i$ joins the first and last. The unused forward chord
$b_i$ joins the second vertex to the third of the next block. Consequently
the $a_i$ are pairwise noncrossing. Chord $b_i$ crosses exactly $a_i,a_{i+1}$
among them. Write $B$ for the matrix with column $i$ equal to $e_i+e_{i+1}$
using cyclic standard basis vectors. Its image is the even-sum subspace of
dimension $m-1$, since successive differences span that subspace.

Two distinct forward chords cross precisely when they have one common block.
Indeed the arc from the second vertex of block $i$ to the third of block
$i+1$ contains an endpoint of each neighbouring forward chord. For $m=2$
both such endpoints belong to the same other chord, so there is no crossing.
Thus the forward crossing matrix is $B^\mathsf{T}B$, including its zero
diagonal. In the order $(a_i),(b_i)$ every completed matrix has the form
$$
M=\begin{pmatrix}
D_a & B\\
B^\mathsf{T} & B^\mathsf{T}B+D_b
\end{pmatrix}
$$
for arbitrary diagonal matrices $D_a,D_b$.

If $D_a$ contains a one, the top rows have rank $m$ because their columns
include the even-sum subspace and a unit vector. If $D_a=0$, projecting the
column space onto the top coordinates gives dimension $m-1$, and the first
$m$ columns span a subspace of dimension $m-1$ in the kernel of that
projection. Hence the rank is at least $2m-2\ge m$. Conversely $D_a=I$ and
$D_b=0$ give the product $\binom{I}{B^\mathsf{T}}(I\ B)$ of rank $m$ by
its leading identity block. This proves the first row and Theorem 2.

## 6. Finite checks and scope

[The checker](../experiments/half_turn.py) builds the graph from its three
shifts. It counts labelled assignments by remaining target capacities and
enumerates Hamiltonian cycles by edge traversal without using the classification.
It reconstructs crossings from endpoint order. For the smallest graphs it
minimizes over every diagonal by binary elimination. The larger tests check
the block identities and attaining diagonals. The [JSON](../results/half_turn.json)
separates those ranges. The five archived large instances test the two explicit
counts against a separate folded sweep. See [verification instructions](../README.md).

All statements here fix the even-size shift $i\mapsto i+m$ on $2m$ sources.
The odd-size family with mutually crossing antipodal chords in
[Section 12](chord-cancellation.md#12-removing-a-dense-interaction-before-computing-the-digits)
uses a different permutation. Arbitrary permutations remain open at the target
time bound.
