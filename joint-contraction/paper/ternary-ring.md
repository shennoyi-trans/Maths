# A single-ring oracle at ternary precision

This note concerns the physical integer in [One ring, equation (3)](one-ring-middle.md).
The local table is \(R(0,0,0)=5\), \(R(0,j,k)=-1\) for \(j\lor k=1\),
\(R(1,0,0)=-2\) and zero otherwise. Each site reads two distinct other
sites. The undirected edges between the two targets of each reader
make one simple cycle. Thus after cyclic relabelling the sole input is
a permutation assigning a reader to each cycle edge. Write \(Z\) for
the sum of products over all site bits. It is an ordinary unsigned
cubic SAT count on three times as many variables by
[Overlapping cycles, Theorem 6](overlap-blocks.md), with all incoming
port prescriptions zero.

The input \(\Phi\) has \(n\) variables of occurrence three and \(n\)
clauses of length three with distinct variables and arbitrary signs.
We give two reductions with different precision costs. Every query
uses the entire physical scalar. Both preserve the same switch wherever
its value is needed. In particular they apply after exact summation over
any independent set as in [Ring runs, Theorem 5](ring-runs.md).

## 1. One query at the first digit

**Theorem 1.** In deterministic polynomial time construct a single
ring of \(12n+u\) sites, where \(u\) is the number of variables having
all three occurrences of one sign, with
\[
                         Z\equiv\#\Phi\pmod3 .
\]
There is no coefficient extraction. Conversely the same digit of
\(Z\) is a cubic counting problem of linear size. Consequently time
exponents \(O(n/(\log n)^\alpha)\) for these modular problems transfer
in either direction for every fixed \(\alpha>0\).

**The local calculation.** Let \(F=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\).
Then \(R(x,j,k)\equiv-(-1)^xF(x,j)F(x,k)\pmod3\).
A length \(k\) word is a permutation of the zero-based edge numbers
of the path \(t,1,2,\ldots,k-1,0\). Its digit at position \(i\) tells
which edge the new row \(i\) reads. Replace an original read of \(t\)
by a read of local site 0. This subdivides one end of a cycle edge.
All words below avoid self reads. For entry \(a=x_0\) and exit \(b=x_t\)
the matrix \(M_{ab}\) sums the product of the \(k\) new rows over the
\(2^{k-1}\) interior assignments. The effective read is \(FM\) modulo
three. Concatenation multiplies the \(M\)'s before applying \(F\) once.

| word | integer \(M\), row-major | \(FM\bmod 3\) |
|---|---|---|
| empty | 1,0,0,1 | 1110 |
| 0231 | 595,−131,54,0 | 1111 |
| 125403 | 14363,−3217,1310,−266 | 1022 |
| 124053 | 14343,−3217,1330,−270 | 1202 |
| 1360524 | 70397,−15939,6434,−1310 | 1120 |
| 1345062 | 70285,−15915,6534,−1330 | 1210 |

These small integers can be checked by setting the path bits, then
summing \(\prod_i R(x_i,x_{p_{w_i}},x_{p_{w_i+1}})\) with \(p\) the
path. The code uses the actual path length even for the external bit.

**A routing of the incidence edges.** Take a perfect matching in the
cubic bipartite incidence graph, numbering its pairs \(V_i,C_i\).
The remainder splits into two matchings. Existence follows by edge
counting in a regular bipartite graph to verify Hall's condition.
Direct one matching as \(V_i\to C_{P(i)}\) and the other as
\(C_i\to V_{Q(i)}\). Both permutations have no fixed points.

Choose a set \(D\) of indices meeting every \(P\)-orbit and containing
no entire \(Q\)-orbit. Indeed assign distinct representatives to all
orbits of both permutations together. Any \(r\) orbits have at least
\(2r\) memberships with multiplicity at most two, verifying Hall again.
Use only the representatives of \(P\)-orbits for \(D\). Orient the
original matched edge from \(C_i\) to \(V_i\) for \(i\in D\), in the
other direction otherwise.

On clause targets the already paired reads are the edges
\(i\to P(i)\) for \(i\notin D\), on variable targets they are
\(i\to Q(i)\) for \(i\in D\). Both are path forests including isolates,
even for orbits of length two. They have \(2n\) vertices and \(n\)
edges, hence \(n\) paths. On each path the first target has a reader
with a free outgoing slot, from the deleted predecessor edge.
The last target lacks an incoming read, from its deleted outgoing
edge in the path description. Join that free reader to the last
target of the next path in a cyclic list using 0231. These neutral
reads create one cycle. Even if a free reader coincides with the new
target, the physical four-site subdivision separates them. Every
direct incidence read has distinct source and target. This argument
includes disconnected inputs.

**The signs.** Let \(x_v=1\) mean the majority literal at variable
\(v\) is true. Let \(y_c\) be a clause bit. Two majority occurrences
use direct reads with factor \(1-[y_c=1,x_v=1]\). Designate the
minority occurrence, or any third occurrence in case of unanimity.
It needs
\[
            (-1)^{x_v}(1-[y_c=1,x_v=b]),\qquad
 b=0\text{ for a minority},\quad b=1\text{ otherwise}.
\]
For a variable reader take 125403 or 1360524 respectively. A clause
reader takes the transpose, 124053 or 1345062. The \(2n\) original
row signs leave just \(\prod_c(-1)^{y_c}\) after the variable signs
cancel. Summing \(y_c\) gives one minus the indicator that all its
literals are false. Multiplication and summation over \(x\) give the
claim. The size is \(2n+4n+6(n-u)+7u\). \(\square\)

In particular the signed sum over exteriors which block every free
site in Ring runs already suffices for this modular reduction. This
is a problem equivalence at one digit, with no runtime lower bound.

## 2. Fixed size for several digits

**Theorem 2.** For any positive precision \(h\), one labelled cycle of
\(30n\) sites suffices for all the queries recovering \(\#\Phi\bmod3^h\).
The number of ordinary queries is at most
\[
             \sum_{j=0}^{\min(2n,h-1)}\binom{2n}{j}8^j .          \tag{1}
\]
The arithmetic and space outside the oracle are polynomial per query
and polynomial in total space, with explicit input precision.

**Proof.** Replace the six rows of the word table in order by
1564230, 0245613, 1256034, 1540632, 1360524, 1345062.
Their effective matrices modulo three agree except that the third
and fourth are negated. Use that same sign on the desired integer
factor, correcting the product of the signs once at the end.

A core row with ordered targets \(s,t\) and words \(w,u\) now has
the exact eight-entry tensor
\[
 C_{wu}(x,y,z)=\sum_{j,k=0}^1 R(x,j,k) M_w(j,y) M_u(k,z).
\]
The desired tensor is \(-(-1)^x\) times the two desired signed
integer factors. Call it \(T\). Thus \(T-C_{wu}\) is divisible by
three in every entry, including the correction of the central row.
This holds as a tensor before identifying any shared indices.

Use the four words \(A,B,C,D=\) 0234561, 0235614, 1204563, 1205634
in this order. The eight tensors for
\(AA,AB,AC,AD,BA,BB,DA,DD\) form a basis over \(\mathbb Z/3^h\).
One verification is to reduce the four \(FM\)'s to 2111, 1000,
2211, 2110 and use the row formula. In lexicographic bit order
the rows modulo three are 21221222, 10212011, 12110011, 20120022,
10110011, 10100010, 10110000, 10100000. The determinant is two
modulo three.

Expand each difference \(T-C_{wu}\) in that basis. Every coefficient
is still divisible by three by invertibility modulo three. Multiply
out the \(2n\) sums of a default tensor and its correction. All
selections of at least \(h\) corrections vanish. Each remaining term
changes only the permutations within seven-site paths, hence has
the same labelled cycle, including when corrections touch. There
are four reads per variable and seven new sites per read. Streaming
the terms proves (1). \(\square\)

## 3. One physical query at arbitrary precision

**Theorem 3.** For \(h\ge1\) there is a deterministic construction of a
single ordinary ring of \(O(nh)\) sites and a known unit \(s\bmod 3^h\)
such that \(Z\equiv s\#\Phi\bmod 3^h\). Construction costs
\(2^{O(h)}+\operatorname{poly}(n,h)\) time and polynomial space.
Only a constant number of different connector words are needed
at a given precision. For connected formulas only invertible
connectors are used. The word search is independent of the formula.
In particular this is a polynomial-time one-query reduction for
\(h=O(\log n)\).

### 3.1 From one ring to a cycle with a matching

Over the integers write
\[
 R(x,j,k)=\sum_y L(x,y)F(y,j)F(y,k),\qquad
 L=\begin{pmatrix}-1&6\\0&-2\end{pmatrix}.
\]
The \(x\)'s are site bits and the \(y\)'s are reader bits. The cycle
alternates these two types, with edge table \(F\) in reader-to-site
order. Each reader is matched by \(L\) to its own site anywhere on
the cycle. Inserting a word on a read gives the cycle edge \(FM\)
exactly. The matching is unchanged. This identity will allow us to
keep the off-diagonal six even at high precision.

Duplicate the edges of one perfect matching of the incidence graph.
If it had multiple components, replace one duplicate in each component
by an edge going from the same variable to the designated clause of
the next component in cyclic order. These new edges have all-ones
table \(J\). All other edges including duplicates have the zero-one
table
\[
        T_e(x,y)=1-[\,y=1,\ \text{the literal at }x\text{ is true}\,],
\]
in variable-to-clause order. Duplicates leave indicators unchanged.
The graph is connected and 4-regular. Take an Euler tour. Its
\(4n\) visits include exactly two visits per vertex.

Replace visit \(i\) by consecutive bits \(X_i,Y_i\) of types site
and reader. On \(Y_i,X_{i+1}\) place the edge table for the step
of the tour, transposing when needed. For visits \(i,j\) of the same
vertex match \(X_i\) with \(Y_j\) and \(X_j\) with \(Y_i\). On
\(Y_i,X_i\) and \(Y_j,X_j\) use diagonal cycle tables, one \(I\)
and the other \(\operatorname{diag}(1,\eta/4)\), where \(\eta=1\)
at a variable and \(-1\) at a clause. Here and below fractions with
unit denominators are taken modulo \(3^h\).

The diagonal edges give \(X_i=Y_i=a,\ X_j=Y_j=b\). The two
matching factors multiply to
\[
        L(a,b)L(b,a)=[a=b]\,4^a .
\]
In particular the unwanted six cancels from the support at **every**
precision, before summing anything else. The two visits share one
bit with weight \(\eta^a\). Summing the clause bits now gives
\(\#\Phi\) as in Theorem 1. Each target edge joins \(X_i,X_{i+1}\).
Its reader is the other visit of the vertex at \(i\), never either
endpoint because the tour has no loops. All subdivisions preserve
legality. The \(4n\) site bits, the matching and the cyclic order
already specify a valid core.

### 3.2 Synthesis from three fixed words

Put \(R_h=\mathbb Z/3^h\). We use \(G_h=\mathrm{GL}_2(R_h)/R_h^\times\),
where units act as scalar matrices. The three six-site letters are
\[
 A=\begin{pmatrix}14363&-3163\\1310&0\end{pmatrix},\quad
 B=\begin{pmatrix}14339&-3163\\1310&0\end{pmatrix},\quad
 C=\begin{pmatrix}14359&-3167\\1310&0\end{pmatrix}.
\]
They are 024153, 024513 and 025413. Their determinants are units.
Every element of \(G_h\) has a positive word of length \(O(h)\)
in these letters, with the empty word allowed.

Here are details of the length assertion. The matrix
\(U=BA^{-1}\) is upper unipotent with off-diagonal \(-24/1310\).
The conjugate \(AUA^{-1}\) fixes a different line. The two cyclic
groups have Zariski closures containing the full unipotent groups
at those lines, since a polynomial vanishing on all integer powers
vanishes on the entire one-parameter subgroup. After a basis change
these are the upper and lower elementary subgroups, which generate
\(\mathrm{SL}_2\) over an algebraic closure. Use the adjoint action
on traceless two-by-two matrices, by conjugation. The closure of
the three generators in this representation is therefore the
connected perfect adjoint group of \(\mathrm{SL}_2\), since every
invertible matrix over the algebraic closure is scalar times a
determinant-one matrix. Both the letters and their inverses have
denominators prime to three. The kernel of the action over \(R_h\)
is precisely the scalars, by commuting with the two off-diagonal
matrix units.

The image is all of \(G_h\). At \(h=1\) the three letters generate
24 projective classes by a finite check. Explicitly start with
\(I\), multiply on the right by each letter and normalize by
the first nonzero entry. The set at distance at most five has
24 elements, the full size. For \(j\ge1\), \(U^{3^{j-1}}\) is
identity plus \(3^j\) times a unit multiple of \(E_{12}\).
The kernel from level \(j+1\) to \(j\) is the additive space
of matrices modulo three modulo scalar matrices, via \(I+3^j D\).
Conjugates of \(E_{12}\) span it. Swapping axes gives \(E_{21}\)
and conjugation by \(I+E_{21}\) adds a nonzero traceless diagonal
component. Reduction to level one already supplies these conjugations.
Induction gives surjectivity and \(|G_h|=24\cdot27^{h-1}\).

Apply [Salehi Golsefidy, Super-approximation II, Theorem 1](https://arxiv.org/pdf/1602.00409#page=2)
to the symmetric adjoint generators. The preceding checks verify
the infinite-group, perfect-closure and denominator hypotheses at
the fixed prime three. This gives a uniform spectral gap at the top
on the finite images. To remove inverses let \(D\) average the four
translations by \(I,A,B,C\). In \(DD^*\) each generator and its
inverse occurs with probability at least \(1/16\), counting the
six choices with multiplicity. Its Dirichlet form thus dominates a
constant times the symmetric one. On mean-zero functions the
operator norm of \(D\) is bounded by a constant below one. From a
point mass the counting-measure \(\ell^2\) distance to uniform
falls below \(1/|G_h|\) after \(O(h)\) steps. Every element occurs.
Delete identities from each word. Length-first exhaustive search
without storing visited states finds the few required words in
\(2^{O(h)}\) time and polynomial space. The test program uses a
breadth-first table for small precisions instead.

For an invertible cycle table \(T\) synthesize the projective
class of \(F^{-1}T\). The only other table needed is \(J\).
For this use \(G=M_{0231}\), whose determinant is \(54\cdot131\).
Set \(P=G^{\lceil h/3\rceil}=\left(\begin{smallmatrix}r&b\\c&d\end{smallmatrix}\right)\).
It has determinant zero in \(R_h\) and \(r\) a unit because
\(G\bmod3\) has first row \((1,1)\) and second row zero. Directly
\[
 F\begin{pmatrix}1&0\\-c/r&1\end{pmatrix}
 P\begin{pmatrix}1&1-b/r\\0&1\end{pmatrix}=rJ.
\]
Both flanking matrices are invertible. Record the product of all
unit multipliers, including \(r\) for each such edge, as \(s\).
There are \(8n\) cycle edges. This proves Theorem 3. \(\square\)

## 4. Trading query length for query number

**Corollary 4.** For \(1\le d\le h\) one may use size \(O(nd)\)
and at most
\[
       \sum_{j=0}^{\min(8n,\lfloor(h-1)/d\rfloor)}
                   \binom{8n}{j}4^j                                  \tag{2}
\]
queries. Preprocessing costs \(2^{O(d)}+\operatorname{poly}(n,h)\),
with polynomial work per call.

Construct the tour at precision \(d\). On each edge divide its
actual integer \(FM\) by the computed unit, lifting the denominator
to any integer representative prime to three. Evaluate this
normalized table at precision \(h\). Its difference from the desired
table is divisible by \(3^d\). Use four single letters whose \(FM\)'s
are independent modulo three, for example the four seven-site words
in Section 2 (their row-major columns have nonzero determinant).
Expand each difference in these four tables. Their coefficients
remain divisible by \(3^d\). Applying multilinearity on the cycle
with **all matching factors unchanged** gives (2). Normalize
unchanged edges individually. A changed edge is a legal subdivision
even if it changes length. This is a bound for the whole streamed
sum including simultaneous changes at consecutive edges.

**Proposition 5 (cost of local equality).** Even allowing arbitrary
legal internal wiring, a replacement of a single read implementing
a diagonal \(FM\) modulo \(3^d\) needs at least \(d\log_{10}3\)
internal sites. Indeed the bottom left entry is \(M_{00}\). With
both boundary bits zero, the all-zero assignment gives the odd
integer \(5^k\) on \(k\) internal rows. Every other assignment
has a selected reader, contributing zero or an even factor. Thus
\(M_{00}\) is odd, including the empty identity connector. Since
its absolute value is at most \(10^k\), divisibility gives the
bound. The \(4n\) diagonal edges in the tour alone cost
\(\Omega(nd)\) with independent replacements, matching Theorem 3.

For a joint replacement of \(b\) distinct reads with distinct target
bits, let \(W(y,x)\) be the effective table between \(b\) reader
bits and \(b\) target bits after inserting \(k\) ordinary internal
rows. These rows read only internal bits and targets. Each boundary
reader contributes a single \(F\) factor on its new read, possibly
direct. Then \(W(\mathbf1,\mathbf0)\) is odd by the same proof.
Requiring \(b\) simultaneous equalities up to a common unit implies
\(k\ge d\log_{10}3\). It also implies \(k\ge b\) for \(d\ge1\)
if every read passes through a distinct new entry site. With direct
reads allowed, a direct read of target \(j\) forces a zero on the
all-one diagonal, impossible. If two boundary readers have the same
entry their \(F\) factors cannot distinguish 01 from 10, giving
identical rows and precluding full rank modulo three. Thus
\[
                       k\ \ge\ \max(b,d\log_{10}3).
\]
The odd-entry argument alone charges the precision once per joint
replacement. For a partition into \(g\) independently synthesized
batches of total size \(4n\), this gives \(\Omega(n+gd)\).

At full precision \(h=\lfloor n\log_3 2\rfloor+1\), the bound (2)
charges order \(n\log(2+d)/d\) in the exponent for \(1\ll d\ll n\).
A hypothetical oracle of exponent \(m/(\log m)^{3/5}\) is charged
order \(nd/(\log n)^{3/5}\) at polynomially bounded \(d\).
Making the latter little-oh of \(n/\sqrt{\log n}\) requires
\(d=o((\log n)^{1/10})\), which leaves the former budget too
large. This quantifies the loss of this accounting. It does not
exclude joint evaluation of the corrections or the earlier
[block interpolation](one-ring-middle.md) at full precision.

## 5. A joint necessary condition on the physical graph

**Proposition 6.** Suppose \(b\ge1\) distinct boundary readers are
connected to \(b\) distinct targets, each target used once inside
the replacement. If \(W(y,x)\) is a diagonal matrix with unit
diagonal entries modulo three (permuting outputs is allowed),
then \(k\ge 2b\). In the internal conflict graph the \(b\) entry
sites and the \(b\) readers of targets (exit sites) must be
disjoint independent sets, each with private neighbours.
There are stronger restrictions when the diagonal is constant.

**Proof.** Direct reads and repeated entries were excluded above.
Modulo three the internal weight is a nonzero sign times the
independent-set test with activity minus one. Two targets read by
the same exit would give identical columns for 01 and 10, so all
exits are distinct. Write \(A,B\) for the entry and exit sets and
\(H(u,v)\) for the signed sum with both sets fixed. Up to a common
sign the boundary table is
\[
                  W=F^{\otimes b}H F^{\otimes b}.
\]
Thus \(H\) has full rank. An edge between two entries kills an
entire row, and likewise for exits and columns. Moreover the
column at zero is nonzero everywhere. Indeed
\(F^{-1}=\left(\begin{smallmatrix}0&1\\1&-1\end{smallmatrix}\right)\)
and the column at \(v=0\) of its tensor power selects the all-one
index, which stays fixed by any output permutation. The all-one
column of the inverse tensor power is nonzero everywhere.
An overlap would force a zero in the column at zero when
that entry is one. This proves disjointness.

For an entry \(a\), compare fixing all entries one and fixing just
\(a\) to zero with the others one. If every neighbour of \(a\)
is also adjacent to some other entry, the same allowed completions
occur, with opposite signs, giving proportional rows. This is
impossible. The same argument works at exits. Hence every entry
has a private neighbour relative to the entry set, and every exit
relative to the exit set.

When the desired table is a common unit times identity,
\(H\) is a unit times
\[
         (F^{-2})^{\otimes b}
          =\begin{pmatrix}1&-1\\-1&2\end{pmatrix}^{\otimes b}.
\]
Every entry is nonzero modulo three, so no edge between \(A\)
and \(B\) is possible either. Applying the private-neighbour
condition on \(A\) now puts at least \(b\) distinct neighbours
outside \(A\cup B\), giving \(k\ge3b\).

In fact every one of the \(2b\) sites has a private neighbour
relative to the **union**. With all boundary sites selected,
turning off any single one changes one local factor from \(2\)
to \(-1\), the same value modulo three. Without a private
neighbour it would leave the allowed completions unchanged and
reverse their sign, impossible at a nonzero entry. Choose \(2b\)
distinct such neighbours. Each can have at most two incidences
to the boundary, one per direction to its unique boundary
neighbour, since a row has distinct targets. Each boundary
site has three internal incidences from two outgoing and two
incoming minus one external incidence. Of the \(6b\) incidences
at least \(2b\) must therefore go to other sites, with capacity
four each. Consequently for common-unit equality
\[
                k\ge\max(\lceil9b/2\rceil,d\log_{10}3).
\]
Here the second bound assumes the equality holds modulo \(3^d\).
No path decomposition assumption is needed.

**A second count.** Put all \(2b+s\) private neighbours into \(P\),
and write \(r=k-4b-s\) for the number of remaining sites \(D\).
At least \(2b-2s\) boundary incidences must go to \(D\).
At least \(2b-s\) boundary sites have exactly one private neighbour.
For each such site \(a\) its unique neighbour \(p\in P\) must
touch \(D\). Indeed with all boundary sites except \(a\) on,
all other private neighbours are forced off. If \(p\) has no
neighbour in \(D\), it is now free and its two choices cancel,
contradicting the nonzero entry of \(H\). These requirements
consume at least \(4b-3s\) incidences on \(D\).

One must check which of the remaining vertices are themselves
blocked. A vertex of \(D\) incident to the boundary is blocked
when all boundary sites are on. It stays blocked when just one
is turned off, since it is not private. Thus the \(2b-s\)
private-to-\(D\) incidences above must go to the subset \(D_0\)
with **no** boundary neighbours. Each site of \(D_0\) has at
least one neighbour within \(D_0\), since an isolate would cancel
the all-on sum. Consequently
\[
 |D_0|\ge(2b-s)/3,\qquad |D\setminus D_0|\ge(2b-2s)/4.
\]
Adding yields \(k\ge 31b/6+s/6\).

**Two reads.** In fact \(b=2\) requires at least twelve sites.
Suppose \(k=11\), so \(s\le4\) and \(|D|=3-s\).
For \(s=1,2,3\), the set \(D_0\) must have at least two vertices
(nonempty, no isolates). Only \(s=1\) allows this, and it still
requires a vertex outside \(D_0\) to take boundary incidences.
For \(s=0\) the only possibility is \(|D_0|=2\), with one further
vertex receiving all four remaining boundary incidences. The
all-on residual graph on \(D_0\) is an edge, with signed sum
\(1-2=-1\). Turning off one boundary bit frees exactly one
private neighbour \(p\). The other vertex incident to the boundary
stays blocked. The new residual signed sum must be the negative of
the old one, since the boundary sign changed and \(H\) did not.
It equals \(-1-I_{D_0\setminus N(p)}(-1)\). Thus
\(I_{D_0\setminus N(p)}(-1)=1\) modulo three, forcing \(p\) to
touch both endpoints. Four such neighbours would need eight
incidences on \(D_0\), whereas its internal edge leaves at most
six. This proves the assertion. For comparison, two independent
copies of 1254063 achieve fourteen sites modulo three, since
its \(M\) is \((70485,-15815,6550,-1330)\) in row-major order
and \(FM\equiv I\). \(\square\)

## 6. Reproduction

Use Python with assertions enabled. The programs use integer
arithmetic. These are finite checks of the mathematical arguments
outside the width paper's Lean project.

* [First digit](../experiments/ternary_ring.py) and
  [record](../results/ternary_ring.json). Run
  **python -B experiments/ternary_ring.py**. Check 518 formulas,
  including all 512 signings of the labelled three-by-three complete
  incidence graph. The residue counts for 0,1,2 are 169,11,338.
  Seven counts are also computed by eliminating the original
  unsigned CNF variables, testing equality over the integers before
  reducing. The tests include a disconnected formula.
* [Fixed-length expansion](../experiments/ternary_lift.py) and
  [record](../results/ternary_lift.json). Run
  **python -B experiments/ternary_lift.py**. Check all 36 local
  ordered pairs at precision 24, and eleven full reductions up
  to precision four. The physical labelled edge list is checked
  on the default, every single correction and samples of higher
  orders. Three raw CNF calculations check different orders.
* [Euler construction](../experiments/ternary_tour.py) and
  [record](../results/ternary_tour.json). Run
  **python -B experiments/ternary_tour.py**. The first three
  projective groups have 24, 648, 17496 classes and maximum
  shortest positive lengths 5,8,11. Check five formulas at
  each precision. The tour sum enumerates all visit assignments
  for up to 16 visits and uses the proved equality for the
  disconnected 24-visit case. Direct unsigned elimination on
  426,696,1128 sites verifies the three physical answers for
  one mixed-sign example. At precision three the unit is 26 and
  the physical residue is 22, recovering five modulo 27.
* [Two-read test](../experiments/ternary_joint.py) and
  [record](../results/ternary_joint.json). Run
  **python -B experiments/ternary_joint.py**. The class tested
  consists of two disjoint target paths, each joining an external
  target to an entry. Relabel internal sites in path order and
  enumerate the split position and every legal reader assignment.
  The counts at sizes two through seven are 1,2,13,80,579,4738.
  Test both output orders. None gives a nonsingular diagonal
  boundary table modulo three. Path pairings joining two entries
  to each other are outside this enumeration.

During exploration the six-site routine in the earlier uniform
checker was mistakenly used on other lengths. Its boundary bit was
fixed at position six. All new words here were recalculated with
length-dependent indexing, independently of that routine. A literal
polarity reversal in the initial Euler prototype was also caught by
a mixed-sign check and corrected before recording the tests.
