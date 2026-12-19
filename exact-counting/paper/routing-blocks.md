# Full signed contraction after summing local paths

This supplements [Mixed wire cycles](disagreement-cycles.md) with a full
integer algorithm for a block model. The distributional bound below
concerns a shuffle of whole blocks, with the interior of each block
fixed. We also determine the parameter on the structured orders in
[Signed central, equation (4)](signed-central.md).

## 1. A deterministic parameter

Take disjoint paths, each a consecutive interval in both orders, with
arbitrary relative block order on blue. Supply their exact signed open
tables at $z=1,w=0$. These can be computed by the subset rule of
Signed central in polynomial time for logarithmic length paths. All
examples below have bounded length. In the order of the four diagonal
entries followed by $00\to11,11\to00$, use the following tables.

| internal blue order | diagonal | remaining two | routing |
|---|---|---|---|
| 10 | $1,0,0,1$ | $2,2$ | turn |
| 021 | $3,0,0,3$ | $3,3$ | turn |
| 24310 | $3,-6,-6,3$ | $0,0$ | straight |
| 3210 | $1,-4,-4,1$ | $0,0$ | straight |
| 045321 | $0,-6,-6,0$ | $0,0$ | straight |
| 0 | $1,1,1,1$ | $1,1$ | unresolved |

For the first row, aligned inputs can stay or flip once in either
position. Unequal inputs can stay or flip twice, with opposite signs
and identical outputs. These cancel even with arbitrary exterior
blocks since both possibilities have even flip count. The other
tables follow by the same finite rule. Generally a turn table vanishes
on unequal inputs, and a straight table has no off-diagonal terms.
Any remaining six-entry table splits into its aligned-input part
(turn) and unequal-input part (straight).

Write $t$ for the number of prescribed turns and $s$ for the
number of unresolved blocks. Insert a dummy turn with both pairs
pinned to zero. Take all unresolved blocks straight initially, and
let $c$ count the directed routing cycles including pinned ones.

**Theorem 1.** The entire $P_q(1,0)$ takes polynomial space and
at most $2^{c-1}3^s$ times a polynomial in input size, given
polynomial-cost tables. With no unresolved blocks this achieves the
$3/5$ exponent whenever $c=O(N/(\log N)^{3/5})$. More generally
the same holds for that bound on $c+s$.

**Proof.** Expand each unresolved table into the two parts. For
a term, the local support makes each routed pair constant. Every
cycle thus carries a single bit. Pin both dummy names, propagate
any forced XORs such as the opposite path's inequality, and enumerate
the remaining component bits. Multiply the local entries. Charge
the sign of the blue subsequence of blocks with off-diagonal entries.
This works because each pair of blocks whose order is reversed has
crossing parity equal to the product of its two internal flip parities.
Each internal parity is fixed by the red input and output. All internal
cancellations therefore survive gluing, including with signed entries.
A change of one routing swaps two successors, increasing the cycle
count by at most one. At $a$ switches there are at most
$2^{c+a-1}$ bit assignments, since at least one cycle is pinned.
Sum over the $\binom sa$ choices. Stream all terms. $\square$

## 2. An exact shuffle average

Delete the straight blocks from both lists, shortcutting their wires.
Every cycle still visits a turn, since a circuit following just one
track must reach the dummy. On the $n=t+1$ turns including the
dummy, let $R,B$ be the respective cyclic successor permutations.
The first return to red-headed names is $RB^{-1}$, so
$c=\#\mathrm{cycles}(RB^{-1})$.

**Theorem 2.** If the relative order of the real turns on blue is
uniform then
$$
 \mathbb E\,2^{c-1}=
 \begin{cases}1&t=0,\\ (t+3)/2&t\ge1.\end{cases}             \tag{1}
$$
The placement of straight blocks may be arbitrary, even dependent
on the turn order. In particular the full signed answer takes
polynomial expected time with $s=O(\log N)$. If the relative order
of all prescribed and unresolved turn candidates is uniform, the
expected enumeration bound improves to $2^s(t+s+3)/2$ assignments.

**Proof.** The dummy anchors a uniform $n$-cycle $B$.
Count subsets invariant under $RB^{-1}$ by writing them as
$R(A)=B(A)$. There are $2^c$ invariant subsets. The empty and
full ones always count. For fixed $A$ of size $0<k<n$ put
$d=|R(A)\setminus A|$. We claim that exactly
$$
                d(k-1)!(n-k-1)!
$$
cycles $B$ take $A$ to $R(A)$. Indeed the cyclic runs of $A$
must start at the $d$ specified elements of $A\setminus R(A)$.
The intervening complement runs start at the $d$ elements of
$R(A)\setminus A$. Anchor one specified start in $A$. Order the
other starts of both types in $(d-1)!d!$ ways. Order and distribute
the remaining elements of $A$ among the $d$ tails in
$(k-d)!\binom{k-1}{d-1}$ ways, and likewise for its complement.
Multiplication gives the claim. For a uniform $k$-set the mean
of $d$ is $k(n-k)/(n-1)$, by counting directed red edges leaving
the set. Dividing by $(n-1)!$ and summing over $k$-sets thus
gives $n/(n-1)$ for each interior $k$. Summing gives $n+2$
for $n\ge2$. Divide by two. In the stronger model every fixed
choice of turn candidates has the same uniform-order property on
its induced list. Apply (1) term by term. $\square$

The quantity in (1) counts assignments after pinning one dummy
cycle, before other pin or support tests. The bound is independent
of the number of individual surviving walks in each block. It
applies to the expectation of the algorithm's cost with the
tables given or computed in polynomial time.

## 3. Structured orders and an alternative deterministic bound

For the compiler in Signed central let $t_0=1+n_{\rm var}+r+3s_{\rm occ}$.
The $2t_0$ turns are in the same order, so there are $2t_0+1$
cycles, two pinned at the dummy. The $t_0$ opposite constraints
pair the $2t_0$ interval bits, one of which is pinned. This leaves
exactly $t_0-1$ free bits. The shuffle assumption therefore matters.

For the all-pair model there is also a useful deterministic identity.
After pinning, each turn of type 10 has magnitude $2^{[x\ne Y]}$,
a binary interaction of its two cycle bits. Its off-diagonal flag
is their XOR. Although the block inversion phase apparently couples
every crossing pair of these flags, it is linear on the cycle bits:
apply the port sorting proof of [Mixed wire cycles, Theorem 1](disagreement-cycles.md)
at the **block** level with all pairs constant. The legal transitions
at this level still stay or flip equal bits. Hence (2) there with
empty exception set gives the whole exterior sign. This argument
also applies with straight blocks of arbitrary signed diagonal
weight and general turn entries. No global sign table is needed.

More precisely form a graph on the cycles with one edge for each
block between the two names' cycles. Keep pins and local weights,
and put the two linear sign factors on their respective vertices.
This is a binary pair-interaction sum, at full precision. For any
given set of $f$ unpinned vertices whose deletion together with
the pins leaves a forest in the underlying simple graph, it takes
$2^f\operatorname{poly}(N)$ time and polynomial space. Enumerate
the assigned bits, absorb loops and pinned incidences into unary
weights, multiply parallel factors, then eliminate leaves by summing
the two values against the parent bit. This works over the integers
even at zeros. In particular the adjacent-swap family of Proposition 5
of Mixed wire cycles gives a path after local summation, although
exponentially many small balls were required for literal coverage.

## 4. Checks

Run `python -B experiments/routing_blocks.py` from the research
directory. The [record](../results/routing_blocks.json) compares
direct site walks with 4,282 pair/single tests and 114 seeded mixed
tests, verifies (1) over every order through eight real turns, and
rebuilds all eight original compiler examples from their physical
permutations and block tables. The largest has 308 sites, 29 cycles,
8,192 assignments after pins and forced inequalities, and count 7
after division by the compiler multiplier. The program uses the
linear phase and checks it against direct inversions at every visited
assignment. These results are outside Lean.

## 5. Local shuffles with arbitrary wiring between windows

**Theorem 3.** Partition the prescribed turns arbitrarily into
ordered groups of positive sizes $d_1,\ldots,d_g$. In the blue
list restricted to those turns, concatenate the groups in the given
order. Independently permute each group's members uniformly. One
can even prescribe the first member of each group and shuffle only
the others. The red order is arbitrary and fixed. All straight and
unresolved blocks can have arbitrary prescribed positions. Then
$$
             \mathbb E\,2^{c-1}\ \le\ \prod_{j=1}^g(d_j+2).
                                                                    \tag{2}
$$
Thus the expected time exponent for the **full** integer contraction
is $O(\log(2+N)+s+\sum_j\log(d_j+2))$. For groups of size
$D=\lceil(\log N)^{3/5}\log\log N\rceil$ with one possibly shorter
remainder and $s=O(N/(\log N)^{3/5})$, this gives the $3/5$
exponent. More generally, except with probability at most $2^{-a}$,
the base-two log of the assignment bound in Theorem 1 is at most
$s\log 3+\sum_j\log(d_j+2)+a$ for $a\ge0$.

**Proof.** First, for a uniform cycle $U$ on $d\ge1$ letters
and **any** fixed permutation $X$ there,
$$
 \mathbb E\,2^{\#\mathrm{cycles}(XU^{-1})}
             =2+|\{i:X(i)\ne i\}| .                              \tag{3}
$$
Repeat the invariant-set count of Theorem 2, now with
$|X(A)\setminus A|$ in place of the number of red exits. When
this vanishes for a proper nonempty set no cycle can realize the
required image. Otherwise the run count is unchanged. Each of the
$m$ moved points contributes $k(d-k)/(d(d-1))$ in expectation
to the exit count for a uniform $k$-set. Each interior size
therefore contributes $m/(d-1)$. The singleton case is immediate.

Condition on the first members. Write $B_0$ for the independent
cyclic closures of the groups, fixing the dummy. They are uniform
cycles even after conditioning. If $\sigma$ cycles the dummy and
the first members in order, then $B=\sigma B_0$. Conjugation
gives the same cycle count for $RB^{-1}$ and
$\sigma^{-1}R B_0^{-1}$. The outside map $X=\sigma^{-1}R$ is
now fixed. Regard its arrows as wires. Process the groups one at a
time. At the current group splice the inverse local cycle into the
outgoing wires and suppress the processed letters. The old permutation
induces a first-return permutation on that group. Newly closed
cycles are among the cycles of this first-return permutation
composed with the inverse local cycle. Indeed trace from a group
letter to the next group letter, skipping untouched letters. Count
only the cycles **entirely within** the group at this step: those
that also visit an untouched letter remain in the suppressed
permutation. In particular the number newly closed is **at most**
the first-return count. Conditional on the past, (3) bounds its
exponential moment by $d_j+2$. The remaining wires still give a
permutation, independent of future local choices. At the end the
dummy contributes one cycle. Iterating conditional expectations
proves (2), including the case of no groups. The time estimate
follows from Theorem 1, the tail by Markov's inequality. $\square$

The proof only uses a first-return count as an upper bound. For
example, a wire leaving a group and returning through the dummy
counts toward that bound but closes only at the end. The theorem
keeps the memberships, group order and every straight-block position
fixed. It changes the turn order **inside** each window. Using this
randomness on a fixed compiled formula would require an additional
value-preservation argument.

Run `python -B experiments/routing_windows.py` to reproduce
[the checks](../results/routing_windows.json). They sum (3) over
89,439 permutation/cycle pairs through size six, testing the identity
for each fixed permutation. Five window layouts include interleaved
memberships, a singleton and contiguous groups.

The same record includes a value-preservation counterexample. Compile
the unsatisfiable formula $(x)\land(\neg x)$, keeping the straight
blocks in place. Swap only the second and third blue turns (block
positions 8 and 10 from zero). The cycle count goes from 21 to 19,
and the signed scalar changes from zero to
$42343346269235926131882334617600$. No scalar rescaling of the
original value can explain this change.
