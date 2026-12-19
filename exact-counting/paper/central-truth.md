# A single interior truth count carries the complete scalar

We continue [Protected turns, Sections 7–8](protected-turns.md).
For a ternary formula $G$ define
$$
       F_G(z)=\sum_{x\models G}z^{|U(x)|},
$$
where $U(x)$ consists of clauses with all three literals true.
These are the sums of the fully cancelled terms in equation (8)
there, grouped by cardinality. We distinguish asking for a specific
set $U$ from asking only for its size. All algorithms here are
deterministic, at full integer precision. Target formulas may be
disconnected. They always have distinct variables in each clause.

## 1. The central coefficient

**Theorem 1.** Let $G(p,q)$ have $N$ variables and clauses
$$
                   \neg x_i\lor x_{p(i)}\lor x_{q(i)}
$$
for two permutations with $i,p(i),q(i)$ distinct at every site.
The following exact reductions hold.

1. A signed 3-CNF with $m\ge1$ clauses and $n$ occurring variables
   can be counted by one query at $[z^{N/4}]F_G$, or at most
   $N/12+1$ queries of the same size at $[z^{N/6}]F_G$, with
   $12\mid N$ and $N\le78(4m+n)+6$.
2. For any such base $G$ of size $6r$, its **entire** polynomial
   can be recovered with $2r+1$ calls at $[z^{2r}]F$ on size
   $12r$. Thus the exponent in an algorithm for just the central
   layer transfers to the full count, with no iterated logarithm loss.

The allowed degree is at most $N/3$, so $N/6$ is the midpoint
of this range. Neither oracle specifies the locations of the all-true
clauses. Unused variables contribute a separate power of two.
For longer input clauses one can first make a chain of binary OR gates
with a forced true final value. The three clauses for $w=a\lor b$
are $(\neg a\lor w),(\neg b\lor w),(a\lor b\lor\neg w)$.
Replicate literals in shorter clauses before the construction.
Each successful input has one extension. Empty clauses and the
empty formula are handled directly. This gives linear size in
the input length.

### Step 1. A parsimonious exact-one system

For each input clause with truth bits $a,b,c$ create five fresh
bits $t,h,k,w,r'$ and use the following four exact-one rows.
Arithmetic in a row is ordinary integer addition.
$$
 a+t+h=b+t+k=h+k+w=t+(1-c)+r'=1.
$$
If $a=b=0$, then $t=0$ would force $h=k=1$.
Otherwise $t=0$ is forced. Hence $t=[a=b=0]$, the last
row requires $t\le c$, and every other auxiliary bit is unique.
Remove negative signs by using a separate symbol for each polarity
present. If both are present add an exact-one row on these two
symbols and a fresh symbol required to be zero. If only one is
present it encodes the value of that polarity directly.
There are $L=4m+b$ rows, where $b\le n$ counts mixed symbols.
The private symbols have only positive occurrences. Symbols required
to be zero will be enforced below.

### Step 2. Exactly three occurrences without losing multiplicity

Here are two six-row exact-one cells. In the first three rows
append ports $a,b,c$, respectively. The other labels denote private
variables numbered 0 through 4. Each private variable appears three
times.

| cell | first three pairs | last three triples | allowed ports and private word |
|---|---|---|---|
| copy | 02, 12, 23 | 043, 341, 104 | 000 gives 00101, 111 gives 00001 |
| zero | 13, 04, 32 | 214, 103, 024 | 000 gives 00011 |

Indeed summing the six equations gives $3\sum x_i+a+b+c=6$,
so the ports must agree. For ports 000 exactly two private bits
are one, and for 111 exactly one is one. Testing the ten pairs and
five singletons gives precisely the displayed table. Each legal
completion is unique.

Repeat every exact-one row three times on **fresh names**.
Each original occurrence now has a triple $(a_j,b_j,c_j)$ of
names. For occurrences of each symbol in a cyclic list, use one
copy cell on each triple and another on $(a_j,b_j,c_{j+1})$.
For a forced zero use the zero cell for the first constraint.
These two partitions use every name exactly twice in addition to
its row. They force the desired values, with unique extension,
including for singleton lists. The construction also separates
repeated symbols from the same source row. The final counts are
$9L+5(6L)=39L$ variables and $3L+6(6L)=39L$ rows.

The resulting cubic bipartite incidence graph splits into three
perfect matchings. Indeed in a positive regular bipartite graph
comparing degrees shows every subset on the left has at least as many
neighbours. An augmenting path search must therefore succeed whenever
a left vertex remains unmatched, since otherwise its alternating
reachable left set would have fewer neighbours. Remove a matching
and repeat. Use the first matching to label rows, and read the
other two as $p,q$. This is polynomial time.

### Step 3. A highest coefficient with unit multiplicity

Use these rows as $G(p,q)$ and interpret the selected exact-one
variables as the **false** bits $f_i$ of its assignment. With
$U$ the all-true clauses, $F$ the set of false bits, and $v$
the number of clauses having two true literals, every satisfying
assignment has
$$
 N-3|U|=|F\setminus U|+v.
$$
This follows by counting true incidences as $2N-|F|$, since
$U\subseteq F$. At equality $F=U$. The clause truth counts
$2+f_i-f_{p(i)}-f_{q(i)}$ then imply
$f_i+f_{p(i)}+f_{q(i)}=1$ at every site, and the converse follows
by substitution. Thus the top coefficient at $39L/3$ is the original
integer count. This uses [Protected turns, equation (10)](protected-turns.md)
in reverse.

If $39L$ is odd append a disjoint triangle with the two opposite
cyclic shifts. Its polynomial is $2+3z$. This gives a base of
size $6r$, with top coefficient $D$ times the answer where
$D=3$ in the supplemented case and $D=1$ otherwise. Write
$H(z)$ for this base polynomial.

### Step 4. Move the answer into the interior

All of the following six-site instances have
$p=(1,0,3,2,5,4)$ in zero-based indexing.

| name | $q$ | polynomial |
|---|---|---|
| A | 234501 | $10+18z$ |
| B | 234510 | $8+18z$ |
| C | 240513 | $20+6z+3z^2$ |

The table can be checked on 64 words per row by rejecting any clause
with zero true literals and counting the threes. The triangle and
this table use ordinary unweighted formulas.

Adjoin $r$ copies of A. The coefficient at $3r=N/4$ in
$HA^r$ is $18^r[z^{2r}]H$ since neither factor has higher
degree than the required respective bound. This proves the first
single-query assertion. To use $2r=N/6$ instead, ask for
$Y_j=[z^{2r}]H A^jB^{r-j}$ at $0\le j\le r$.
The signed combination
$$
 \sum_{j=0}^r(-1)^{r-j}\binom rjY_j
       =[z^{2r}]H(A-B)^r=2^r[z^{2r}]H                         \tag{1}
$$
cancels every assignment of the base outside the target layer.
Divide by $2^r D$. All query sizes are $N=12r$.
The quarter extraction is a top term for this particular disjoint
construction, even though it is interior to the universal range.
The central extraction cancels lower base terms explicitly.

### Step 5. Recover the whole distribution

As $A-B=2$ and $10B-8A=36z$, the same $Y_j$'s evaluate the
functional $\mathcal L(W)=[z^{2r}]HW$ on $1,z,\ldots,z^r$.
Use
$$
 2^{r-d}36^d z^d=(A-B)^{r-d}(10B-8A)^d
$$
and expand for $0\le d\le r$. Now for $1\le j\le r$ in order
ask for $\mathcal L(A^{r-j}C^j)$. Its argument has degree $r+j$
and leading coefficient $18^{r-j}3^j$. Subtract the already known
terms and divide by that leading coefficient. This determines
$\mathcal L(z^{r+j})$. These are all coefficients of $H$
in reverse order. The arithmetic has polynomial bit lengths by
the displayed integer identities and the bound of $2^N$ on
each query. The process takes polynomial working space. $\square$

The method uses disjoint factors to cancel an exact coefficient.
It does not give an algorithm for the central oracle. The distinction
between the coordinates here and the middle moment in
[Signed central](signed-central.md) is important: the new query
counts ordinary satisfying assignments in one truth layer.

## 2. Even diagonal slack equations can retain the entire problem

**Theorem 2.** From any nonempty ternary signed input with no unused
variables, repeat its last clause if needed to make the clause count
$m$ even. There is a positive cubic formula on $N=57m/2$
variables with a specified set $U$ of $7m/2$ clauses such that
$N_U$, in the notation of Protected turns, is exactly the input
count. Its slack matrix $K=2I$ has zero nullity and the actual
slack is $50m$. This time the oracle is given the set, not merely
its cardinality.

**Proof.** A member of $U$ forces all three entries to one.
Every other clause must have both colours. Use disjoint triples
of fresh bits in $U$. Each forced one still has two sockets.
Use $6m$ new bits, each in a mixed triple with two distinct
forced ones, forcing the new bit to zero. We now have
$9m$ free one sockets and $12m$ free zero sockets.

Make pairs $(x_i,y_i)$ representing a logical bit and its opposite
on a cycle of any required positive length. Add the mixed triples
$(x_i,y_i,0)$ and $(y_i,x_{i+1},1)$. These imply
$x_i+y_i\ge1$ and $y_i+x_{i+1}\le1$, so all $x_i$ agree
and each $y_i$ is their complement. Each member of a pair has
one spare socket. Negative source occurrences exchange the two
spare sockets. A cycle of length one is legal.

For source literals $a,b,c$ use one pair per occurrence and three
more pairs for a private cycle representing $z$. Impose
$$
 (a,b,z),\quad(\bar a,\bar z,0),\quad
 (\bar b,\bar z,0),\quad(\bar z,c,0)
$$
as mixed triples. The first three force $z=\neg(a\lor b)$.
The last is exactly the remaining clause test. Use one distinct
negative socket of $z$ per negative appearance. Put the three spare
bits $\bar c,z,z$ in separate triples with one zero and one one.
These add no constraint. Every legal input extends uniquely.

There are $6m$ pairs using $6m$ constants of each kind on their
cycles. The test and spare triples use $6m$ more zeros and $3m$
more ones, exactly the remaining supply. To give two distinct ones
to each forced zero, take the list of one variables twice in the same
order and use consecutive sockets. All rows have distinct variables.
There are $21m/2+6m+12m=57m/2$ variables, each used three times.
Since all signs are positive, $M=0$, $t_0=N$, $K=2I$,
and $d=2N-2|U|=50m$. There are $12m$ false bits and
$14m$ two-true clauses, in agreement with the slack identity.
$\square$

In particular, eliminating every free coordinate of $K$ does
not by itself resolve the contribution of dense corrections.
A preliminary signed seven-variable copy construction gave a
singular matrix on the three-clause test in
[the rejected construction](../experiments/middle_embedding.py).
The positive construction avoids that issue.

## 3. An exponential list can still have a short exact sum

Take cyclic shifts $p(i)=i+1,q(i)=i+2$ on $n\ge3$ sites.
For a nonconstant word, satisfaction is equivalent to isolated
false bits. Indeed two consecutive false bits after a true one
violate its clause. If there are $k$ false bits, the $k$
positive gaps of true bits between them have total $n-k$.
The all-true clauses occur at the false bits followed by a gap
of length at least two. Thus the constant term of $F_G$ is
$2+2[2\mid n]$, counting the two constant words and possible
alternating words. At $j>0$ the exact coefficient is
$$
              \sum_{k=j}^{\lfloor(n-j)/2\rfloor}
              \frac nk\binom kj\binom{n-2k-1}{j-1}.             \tag{2}
$$
Mark a starting false bit, choose the $j$ longer gaps, then
distribute $n-2k$ extra true bits positively among them.
Divide by the $k$ possible marks. This computes the whole
polynomial in polynomial time without enumerating the corrections.

For $n=6r+1$, $K=I+P+Q$ is invertible over the rationals:
a kernel vector has period three by subtracting consecutive rows,
so is constant and hence zero. Already the term $j=r,k=2r$
in (2) has at least $\binom{2r}r$ solutions. Their slack is
$3r+1$, and all vectors of corrections in (11) of Protected
turns are distinct because the matrix is invertible. Consequently
explicit enumeration of these vectors is exponential even for
this elementary family. The polynomial gap sum exploits their
mutual dependence. Generalizing that aggregation to arbitrary
$p,q$ in Theorem 1 would address the actual bottleneck.

## 4. Reproduction and limits

Run with Python assertions enabled in the research directory.

    python -B experiments/central_truth.py
    python -B experiments/monotone_middle.py
    python -B experiments/middle_embedding.py

The [central certificate](../results/central_truth.json) checks
the port tables, all input assignments of eight source formulas,
the exact lifted rows on every satisfying assignment, 48 small
base histograms and both reconstruction procedures. For 36
twelve-variable combinations it also enumerates the padded instance
directly. Formula (2) is checked through 16 sites. The large compiled
orders are verified by local uniqueness and construction, not by
enumerating their full truth tables. The [positive certificate](../results/monotone_middle.json)
checks 27 sources and 26,352 logical and private assignments, and
exhausts the pair comparisons through eight pairs. It includes the
physical rows of three outputs. These results are mathematical
arguments and integer tests outside Lean.

## 5. An unrestricted-density bound for fixed orders

For a fixed pair $p,q$ define the integer
$$
           k=\#\{i:p(q(i))\ne q(p(i))\}.
$$
This counts failed commutations, not distances from any specified
pair of commuting orders. Use the Boolean contraction bound and digit
model of [Loop interaction, Proposition 6](../../joint-contraction/paper/loop-interaction.md).

**Theorem 3.** The whole polynomial $F_{G(p,q)}$ on $n$ sites
can be computed in polynomial space with time exponent
$$
  O\left(\log(2+n)+
    \frac{n^{7/8}+\sqrt{nk}}{\sqrt{\log(2+n)}}\right).            \tag{3}
$$
In particular $k=O(n/(\log n)^{1/5})$ suffices for the $3/5$
exponent. The same bound works for arbitrary literal signs on the
same triples and any product of constant-arity local integer tables
on those triples, with polynomial bit lengths and polynomial-time
access, tracking one additive statistic of polynomial range.
The construction below the partition step also gives a direct
elementary enumeration algorithm.

**Proof.** Draw both directed arcs $i\to p(i),i\to q(i)$ with
multiplicity. For an integer $D\ge1$ form a nonnegative integer
matrix
$$
   W_{ia}=\sum_{0\le b,c<D}[q^c p^b(i)=a].
$$
All row and column sums are $D^2$. With directed edges counted
once each, put
$J=\sum_{i\to j}\|W_i-W_j\|_1$. Then
$$
              J\le 4nD+D^2(D-1)k.                              \tag{4}
$$
Indeed comparing $i$ with $p(i)$ shifts the $b$-interval by
one, giving at most $2D$ per row. For $q(i)$, first replace
$p^b q(i)$ by $q p^b(i)$. At most $bk$ starting points
can change, since the $b$ adjacent exchanges each encounter the
defect set under a bijection. Outer permutations preserve the
bound. Thus the additional total is at most
$2Dk\sum_{b<D}b$. The remaining shift in $c$ costs at most
$2nD$.

For each column $a$ and threshold $1\le t\le D^2$, use the
set of rows with $W_{ia}\ge t$. It has at most $D^2$ members.
Each vertex belongs to exactly $D^2$ sets, with occurrences
counted, and the sum of the crossing arc counts of these sets is
$J$ by the integer level-set identity. On any current remaining
vertex set, intersect all sets with it and count only arcs with both
endpoints remaining. The sum of the sizes is its cardinality
times $D^2$, and the total crossing count is at most $J$.
If this remaining set has at least $n/2$ vertices the average
bound alone would give $2J/(nD^2)$. For a uniform guarantee
down to the last vertex use the following more precise argument.

Charge each vertex $i$ the local cost
$$
       w_i=\sum_{i\to j}\|W_i-W_j\|_1 /D^2.
$$
Sum these costs over the members of each intersected set and
then over all the sets. The result is $D^2\sum_{i\ {\rm remaining}}w_i$,
at least the sum of all internal crossing counts. There must be a
nonempty intersected set whose crossing count is at most its
own total charge. Remove such a set and repeat. Each arc crossing
the final partition is counted when the first endpoint is removed.
The number of directed crossing arcs is consequently at most
$$
                     J/D^2\le4n/D+(D-1)k.                       \tag{5}
$$
This deterministic charging argument is important when the defects
are concentrated on a small subset of the graph. It avoids a
logarithmic number of recursive separator losses. Enumerating the
columns and their distinct positive levels suffices, as identical
thresholds give identical candidate sets.

For direct enumeration fix the read bit on each crossing arc,
requiring all copies of a given bit to agree at their source of
values. Enumerate the bits internal to a part and return the local
polynomial, imposing all assigned reads at their actual sites.
Multiply and sum. No path or occurrence is replaced. The direct
time exponent is $O(\log(2+n)+D^2+4n/D+(D-1)k)$.

For the stated contraction bound take
$D=\max(1,\lfloor\min(n^{1/8},\sqrt{n/\max(k,1)})\rfloor)$.
Then $D^2\le n^{1/4}$, and (5) is
$O(n^{7/8}+\sqrt{nk})$. Pack whole parts by next fit into
bins of capacity $\lceil n^{3/4}\rceil$. There are $O(n^{1/4})$
bins, and merging cannot increase the number of crossing arcs.
Use one Boolean wire per crossing read. A bin checks all outgoing
copies of its assigned variables and evaluates every clause based
there. Guess local degrees of the polynomial and signed binary
digits of the local entries. Their total guessing cost is
$O(n^{1/4}\log(2+n))$ in the exponent, since all lengths are
polynomial by the product bound before cancellation. Local degree
and local work exponent are $O(n^{3/4})$ up to logarithms.
They fit the $9/10$ power of a sufficiently large constant times
$n^{7/8}+\sqrt{nk}$. At fixed digits use one bit more than
the number of shared wires as precision for the Boolean count,
subdividing by equality if necessary. Restoring powers, signs
and total polynomial degrees outside and streaming all guesses
gives (3). $\square$

The argument also permits choosing the decomposition into three
incidence matchings when counting the truth polynomial on arbitrary
cubic signed formulas. Keep all original signs attached to the
occurrences. In that application the signs are independent of the
assignment of the three edge classes. In the special two-permutation
oracle of Section 1 only the stated inputs are required. No bound
of the required size on $k$ for general inputs follows from the
reduction. If the degree-four wiring has a uniform positive edge
expansion, (5) in fact forces linear $k$: sum the cut lower
bounds over parts for a sufficiently large constant $D$, noting
that each crossing arc is counted twice.

Run `python -B experiments/commuting_bins.py` for
[the partition replay](../results/commuting_bins.json). It compares
full coefficient vectors by direct shared-bit contraction on 216
tests and checks nine larger partitions. The digit solver in (3)
is used in the analysis, not benchmarked in this replay.
