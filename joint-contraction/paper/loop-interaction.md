# Conditioning the loops and an exact expansion of the remaining return

We continue [the loop expansion](loop-precision.md) for the two six-variable
SAT blocks of [boundary cycles](boundary-cycles.md). This note gives two
different algorithms on the **closed** network. The first computes a band
of binary digits at every active size. The second computes whole integer
coefficients of a different polynomial, including its two ends. We use
the original permutations throughout. Auxiliary variables in the two
algorithms have different meanings.

## 1. Exact interactions between intact cycles

Let the two matchings of colors 0 and 1 join the left site \(i\) to the
right sites \(\rho i,\sigma i\). Color 2 joins identical indices. Use the
matrix \(L\) obtained by summing color 2 in Section 5 of the loop expansion.
Let \(C_k\) sum its product at \(k\) active endpoints, normalized by
removing the common factor \(\beta^n\), and put \(D_k=2^{-k}C_k\).
Let \(X\) mark \(k\). Write \(\ell_{ij}\) for the odd part of a nonzero
entry of \(L\), setting it to zero for a forbidden pair. Define
\[
 u=\ell_{30},\quad q=\ell_{03},\quad
 \alpha=uq,\qquad \gamma=2\ell_{33}/\alpha.
\]
Here \(u=f_3/4,\ q=q_3\). Since \(L_{33}\) has valuation three,
\(\gamma=L_{33}/(f_3q_3)\) has valuation one. Five guard bits suffice
for computing all odd parts before reducing modulo \(2^h\).

Collapse each alternating cycle \(r\) to a vertex of weight \(d_r\),
its number of left sites. Each color-2 wire becomes an undirected edge
of the multigraph \(J\). Keep loops once. For a vertex set \(I\) let
\(e(I)\) count all its internal edges with multiplicity.

**Proposition 1.** The exact part of \(\sum D_k X^k\) in which
the bits never change around any cycle is
\[
             \sum_{I\subseteq V(J)}
               \gamma^{e(I)}\prod_{r\in I}\alpha^{d_r}X^{2d_r}.       \tag{1}
\]
In particular a bundle of \(m\) links has just the interaction
\(\gamma^m\) when both ends are selected. At parity this recovers
the independent-set polynomial, with the given vertex degrees.

**Proof.** A selected cycle has mask 3 everywhere. Give each selected
left endpoint weight \(u\) and each selected right endpoint weight
\(q\). A selected pair needs the additional odd factor
\(\ell_{33}/(uq)\) and exactly one power of two. Empty endpoints
have unit weight. Explicitly, the powers of two remaining after
removing \(2^k\) equal the number of selected pairs by Theorem 4
of the loop expansion. This proves (1), regardless of direction.

**Proposition 2.** Fix the set of \(b\) changes of bit along all
the cycles. Reject an odd number on any one cycle. Fix one initial
bit on each cycle with changes. All masks there are now known. Let
\(V\) be the remaining cycles. Their total contribution has the form
\[
   2^{b/2} K X^a
   \sum_{F\subseteq I\subseteq V}
       \gamma^{e(I)}\prod_{r\in I}\alpha^{d_r}\gamma^{l_r}X^{2d_r}.
                                                                    \tag{2}
\]
Only edges between vertices of \(V\) are counted in \(e(I)\).
Here \(a\) is the number of active fixed endpoints. Initially
\(K=1,\ F=\varnothing,\ l_r=0\). For a link with both masks fixed,
multiply \(K\) by \(\ell_{ij}\), and by two more if \(i=j=3\).
For a link to an intact cycle \(r\), use these rules.

| Fixed mask | Update |
|---|---|
| 0 | No change |
| 3 | Multiply \(K\) by the fixed endpoint's \(u\) or \(q\), increment \(l_r\) |
| 1 or 2 | Force \(r\) into \(F\). Multiply \(K\) by the odd part with the other mask set to 3, divided by the **other** endpoint's \(u\) or \(q\) |

**Proof.** A singleton cannot face an empty endpoint. The last rule
therefore replaces exactly one default weight at an already forced
endpoint. In the middle rule a selected partner needs the same
correction as in (1). Each fixed-fixed double pair pays its own
extra bit. The general valuation is \(b/2+z\), where \(z\) counts
all double pairs. Allocating the powers of two globally in this
way avoids dividing arbitrary individual links by nonunits.
The classification is disjoint and exhaustive, also for parallel
edges and changes on both shores. Summing (2) over even change sets
and initial bits gives the entire polynomial. In particular, (2)
is valid at counting precision even when almost every cycle changes.

## 2. A band with many short cycles and arbitrary root topology

**Theorem 3.** Suppose that, after deleting a supplied set of \(q_0\)
vertices, dropping loops and merging parallels, \(J\) is the line
graph of a supplied simple graph \(H\). Equivalently, intact cycle
vertices outside the deletion set can be labelled by distinct edges
of \(H\), two distinct labels sharing an endpoint precisely when
their vertices are adjacent. This can be checked in polynomial time.
For any \(1\le h\le n\), all \(D_k\bmod 2^h\) are computable in
polynomial space and time
\[
          2^{O(q_0+h\log_2(2+n/h))}\operatorname{poly}(n).           \tag{3}
\]
This reaches the target exponent \(O(n/R^{11/20})\) for
\(q_0=O(n/R^{11/20})\) and \(h=O(n/(R^{11/20}\log R))\),
where \(R=\log_2 n\). There is no bound on the number of cycles.

**Proof.** In (2) only \(b\le 2h-2\) matters. The binomial count
of their locations and at most \(b/2\) initial bits together cost
\(2^{O(h\log(2+n/h))}\). Branch on the intact deleted vertices,
checking forced choices. Absorb their sizes, edges and weights into
the prefactor and the one-vertex weights. Absorb each remaining loop
into its one-vertex weight by multiplying by \(\gamma\).

Among the remaining vertices, guess exactly the set \(T\) of selected
vertices incident to a selected nonloop edge. It has at most
\(2(h-1-b/2)\) elements in a surviving term. Check that every vertex
of \(T\) has a neighbor in \(T\). Multiply in all their vertex
weights and all powers of \(\gamma\) for their internal edges.
Exclude their outside neighbors. Check the outstanding forced
vertices are available and pairwise nonadjacent, include them, then
exclude their neighbors. These choices leave the independent-set
polynomial of an induced subgraph of the line graph. Every feasible
selection determines just one \(T\). This proves both the bound on
exceptional choices and the absence of extra multiplicity.

The last polynomial is the sum over **all** matchings of the
remaining root edges, with their individual weights \(w_e(X)\).
Discard isolated vertices and add one isolated vertex if needed
to give \(2s\) vertices. On the complete graph put weight
\(1+Y w_e(X)\) on a real edge and 1 elsewhere. In the unsigned
perfect matching sum the coefficient at \(Y^t\) is the weight sum
of the \(t\)-edge matchings times
\[
                         (2s-2t-1)!! .
\]
Indeed the other vertices can be paired arbitrarily, even on pairs
where the available real edge did not contribute its marked term.
The empty pairing has multiplicity one. Every multiplier is odd
and invertible. This also handles nonuniform cycle sizes.

Use the Pfaffian correction in [sign jets, Section 6](sign-jets.md)
and the streaming implementation in [loop precision, Section 7](loop-precision.md).
For clarity, the signed matching weights turn unsigned by multiplying
by \(1-2\) at every crossing. Terms with at least \(h\) marked crossings
vanish. At most \(4(h-1)\) vertices participate in marked crossings.
For each such vertex subset the correction is the signed subset
convolution of the unsigned matching family with the Pfaffian of
the negated matrix. The latter inverts the Pfaffian family since
a fixed nonempty matching has alternating sum zero over subsets
of its edges. Multiply the correction by the complementary Pfaffian
and the shuffle sign. The small unsigned sums on \(2j\) vertices can
be computed by inclusion-exclusion over vertices in the \(j\)th
power of the edge sum and exact integer division by \(j!\) before
reduction. Polynomially many bits suffice using polynomial representatives.
The degrees of \(X,Y\) can be truncated at \(2n,n\) respectively.
This proves (3) with the stated space bound. \(\square\)

For **any simple cubic graph** \(H\), orient the triangle of its
three incident edges at each vertex cyclically. Each edge of \(H\)
thereby has two incoming and two outgoing arcs. Install one alternating
four-cycle there, using its two left ports for outgoing and its two
right ports for incoming arcs. Relabel the third matching to identity.
Then \(J=L(H)\) and the number of alternating cycles is \(n/2\).
The earlier direct code paid one initial bit for every such cycle.
Here they are summed jointly, even if \(H\) has no simple geometry.
This is a construction of real return permutations. The algorithm
does not assume arbitrary input permutations can be changed to these.

The restriction has content. The same port construction applied to
an Euler orientation of \(K_{4,4}\) realizes a graph with a vertex
having three mutually nonadjacent neighbors. Such a triple cannot
neighbor an edge of a line graph because that edge has only two
endpoints. Even connected examples require linearly many deletions.
Take a ring of \(t\ge3\) copies of \(K_{4,4}\), remove one fixed
edge \(a_i b_i\) per copy and add \(a_i b_{i+1}\). Each copy still
contains a disjoint induced claw away from the rewired endpoints.
The resulting connected four-regular graph has \(n=16t\) links
and needs at least \(t\) deletions for this test.

## 3. A second expansion directly over the integers

Return to the original scalar \(Z=3^{-n}\sum_x\prod_i G(x_i,x_{\sigma i},x_{\rho i})\).
The table in binary index order is
\((1837,220,4855,592,1595,188,4175,500)\). Write
\[
 A=(1837,4855,1595,4175),\quad B=(167,20),\quad
 C=(0,1764,-504,0).
\]
There is an exact identity \(167G(a,b,c)=A_{ab}B_c+cC_{ab}\).
The two equal-bit rows have identical ratios. Mark only the true
dependence of the return on the forward pair:
\[
 P(t)=\sum_x\prod_i \big(A_{x_i x_{\sigma i}} B_{x_{\rho i}}
                    + t x_{\rho i} C_{x_i x_{\sigma i}}\big),
 \qquad P(1)=501^n Z.                                             \tag{4}
\]
At \(t=0\), the product of \(B\)'s can be moved onto the original
sites by bijectivity. The sum becomes a product of traces of
\(\operatorname{diag}(B)A\) around the cycles of \(\sigma\).
Equation (4) is an auxiliary identity for direct returns, independent
of the loop gauge or any Cauchy interpolation parameter.

**Theorem 4.** The degree of \(P\) is at most \(\lfloor2n/3\rfloor\).
If \(3\mid n\), its coefficient at the limit is
\[
 [t^{2n/3}]P=(-619872069600)^{n/3}
     \#\{y\in\{0,1\}^n:\ y_i+y_{\sigma i}+y_{\rho i}=1\ \forall i\}. \tag{5}
\]
The equations use integer sums with multiplicities. For any \(d\)
between 0 and \(n\), let \(\nu\) be the nullity of
\(I+P_\sigma+P_\rho\) over \(\mathbb F_2\), with permutations acting
on functions by evaluation at the image. All integer coefficients
with \(2n-3j\le d\) can be computed in polynomial space and time
\[
            2^\nu \sum_{v=0}^{d}\binom nv\,\operatorname{poly}(n).   \tag{6}
\]
All coefficients with \(j\le d\) separately cost
\(\sum_{v=0}^{d}2^v\binom nv\,\operatorname{poly}(n)\).

**Proof.** In any assignment a marked row must have pattern 011 or
101. Write \(w=|x|\) and \(m\) for the number of markable rows.
Each uses a distinct return one and a forward zero, with each zero
available twice. Hence \(m\le w,\ m\le2(n-w)\).
More precisely, any row with fewer than two ones uses a forward
zero in an unmarkable row, and a row with three ones uses an
unmarkable return one. Thus the number of rows with sum different
from two is at most
\[
           2(n-w)-m+w-m=2n-w-2m\le 2n-3m.                     \tag{7}
\]
If \(m=2n/3\) then all rows sum to two. Conversely all rows summing
to two imply \(w=2n/3\) by counting incidences. Each zero occurs
once in each position. There are \(n/3\) rows of each of 011,101,110.
The first two are necessarily marked at this degree. The last
contributes \(4175\cdot167\). This proves (5) with \(y=1-x\).
The upper limit is attained, for example by the two opposite cyclic
shifts on a number of sites divisible by three.

The binary syndrome of \(x\) is supported on the bad rows of (7).
Enumerate syndromes of weight at most \(d\), solve the binary system,
and for each consistent syndrome enumerate the affine kernel. Each
assignment occurs at most once. Recheck the integer row counts and
multiply its eight types of linear factors, retaining the wanted
coefficients. This proves (6). For the other end, choose the marked
rows and a direction 011 or 101 on each. Pin all three bits, including
the return partner, rejecting conflicting pins. Each unmarked factor
is a two-site weight on a cycle and a unary at its actual return.
Their product sums by two-state traces with the pins. This proves
the second cost bound, including coincident indices. All integer
products and sums have polynomial bit length. \(\square\)

## 4. Simultaneous vanishing on independent random return permutations

**Theorem 5.** For independent uniform \(\sigma,\rho\),
\[
 \Pr\{\exists j:\ 2n-3j\le n/40,\ [t^j]P\ne0\}
       \le (n+1)^3\,2^{-n/40}.                                  \tag{8}
\]
Also \(\mathbb E 2^\nu\le n+1\), so the expected cost in (6) is
at most a polynomial times the binomial sum. Both claims concern
random input permutations.

**Proof.** Write \(y=1-x\). Under (7), all but at most \(n/40\)
rows of the three-column table \((y,y\circ\sigma,y\circ\rho)\)
have weight one. Its column weights are equal to some \(s\) with
\(13n/40\le s\le 7n/20\) by summing row weights. For any fixed
first column of weight \(s\), each specified pair of other columns
of that weight has probability \(\binom ns^{-2}\). Counting tables
already includes all first columns. With \(H\) binary entropy, the
number of candidate tables, ignoring the column restriction, is at most
\[
  \sum_{i\le n/40}\binom ni 3^{n-i}5^i
   \le (n+1)2^{nH(1/40)}3^{39n/40}5^{n/40}.
\]
Use \(\binom ns\ge 2^{nH(13/40)}/(n+1)\), by taking the mode of
the binomial distribution with parameter \(s/n\). The exponent
after both denominators is below \(-1/40\) per row, as witnessed by
\[
   2\cdot3^{39}5\cdot40^{40}13^{26}27^{54}<39^{39}40^{80}.
\]
This proves (8) by the first moment. For the kernel, fix a binary
vector of weight \(s\) and expose \(\sigma\). There is at most one
image under \(\rho\) which makes the syndrome zero, so its probability
is at most \(1/\binom ns\). Sum over all vectors and weights. \(\square\)

## 5. Compressing corrections relative to a chosen reference

For the low-degree end of (4), it is enough to transmit which
positions are marked. The signs, the direction of the change and
the actual three-way dependencies are all retained locally. A more
general parameter is available because there are **three** distinct
return ratios. For \(p=00,01,10\), use
\[
 (b_{p0},b_{p1})=(167,20),(4855,592),(1595,188)
\]
respectively. Give every row an arbitrary reference \(p_i\) and
write
\[
 b_{p_i0}G(a,b,c)=A_{ab} b_{p_i c}
                  + c (b_{p_i0}G(a,b,1)-b_{p_i1}A_{ab}).          \tag{9}
\]
The correction vanishes for both equal-bit rows at reference 00,
or for the chosen unequal row at the other two references. The
fact that \(c\) is a *single* bit is essential.

**Proposition 6.** The full integer contributions with at most \(d\)
corrections from (9), by degree, can be computed for any references
in polynomial space and time of base-two logarithm at most
\[
           O\big((n^{7/8}+d\log(2+n/d))/\sqrt{\log n}\big),         \tag{10}
\]
using zero for the entropy term when \(d=0\). This includes the
first \(O(n/(R^{1/20}\log R))\) degrees of (4) in the target time.

**Proof.** Order sites along the cycles of \(\sigma\), cutting long
cycles into paths and packing whole short cycles into bins with
capacity \(O(n^{3/4})\). There are \(O(n^{1/4})\) bins and cuts.
A marked position \(i\) replaces the edge matrix \(A\) at \(i\)
by the parenthesized matrix in (9), and its unary at site \(\rho i\)
by \((0,1)\). All other edge matrices and unaries are unaltered.
For each ordered bin pair guess the count of marked positions
among its return links. Guess the cut bits too. For a list of \(m\)
links and count \(j\), encode the chosen subset in
\(\lceil\log_2\binom mj\rceil\) shared bits, rejecting invalid
indices. Internal choices may be summed in the bin. The sum of
all lengths is at most \(O(\sqrt n)+\log_2\binom n{\sum j}\),
by concatenation and the fixed counts. The source and target now
use the same selected positions, with **no** separate bit for an
orientation or return value. Each bin is evaluated by path products,
with any internal subset sum costing at most \(2^{O(n^{3/4})}\).

The \(2^{O(\sqrt n\log n)}\) guesses and digit reduction are as
in [boundary cycles, Sections 5 and 7](boundary-cycles.md). Use
a modulus larger than twice the absolute integer sum bound, e.g.
\(2^{40n+2}\) since each factor in either branch is below \(2^{26}\)
in magnitude and there are at most \(4^n\) terms. Interpret the
final residue as signed. The Boolean contraction uses one digit per
bin and scale a large constant times the numerator of (10).
The maximum degree after subdivision is \(O(n^{3/4})\), within
the \(9/10\) power of the scale, as is the exponent of the entry
oracle. Its count at fixed digits needs only the shared bit count
plus one in precision. Applying the same source contraction bound
gives (10). \(\square\)

There is an exact limitation on combining such sparse expansions by
covering strings even if we test only **active** returns. For
\(4\mid n\), alternate \(n/2\) data sites and \(n/2\) auxiliary
sites around a single cycle \(\rho\). Fix all auxiliary bits to one.
Let \(\sigma\) consist of \(n/4\) transpositions on the data sites
and fix all auxiliary sites. On each data pair use one of 00, 01 or 10.
Their two ratio labels are respectively \((0,0),(+,-),(-,+)\).
Any two such label strings differ in both positions on each pair
where their choices differ. A ball of radius \(d\) around *any*
reference contains at most
\(\sum_{i=0}^{d}\binom{n/4}{i}2^i\) of the \(3^{n/4}\) strings,
by comparison with one string in the ball and the triangle
inequality. All data rows have return bit one. Hence for \(d=o(n)\)
even covering each assignment by one expansion of individual degree
at most \(d\) needs \(2^{\Omega(n)}\) references. Indeed every
nonmatching active row has nonzero slope and every constant part is
positive, so the product has degree exactly the number of mismatches.
The signed polynomial sum has no such pointwise requirement.

### Linear recovery with the boundary left open

There is a stronger rank obstruction when the recombination is required
to work before summing the boundary. Take \(m=2a\) sites in \(a\)
transpositions of \(\sigma\) and open their returns into independent
column bits. Keep all \(x\)'s as row bits. A permutation of the return
ports merely permutes columns. For one transposition the table is
\[
 T_{(x,y),(c,d)}=G(x,y,c)G(y,x,d),\qquad
 T=\begin{pmatrix}
 3374569&404140&404140&48400\\
 7743725&912740&944240&111296\\
 7743725&944240&912740&111296\\
 17430625&2087500&2087500&250000
 \end{pmatrix}.
\]
The gcds of the minors of sizes 1 through 4 are
\(1,252,23814000,0\), by direct integer expansion. Hence its nonzero
Smith factors are \(1,252,94500\), with valuations \(0,2,2\).
The same valuations apply with normalization by odd powers of three.
Tensoring the Smith changes of basis gives the exact minimum inner
dimension of \(T^{\otimes a}\) modulo \(2^p\),
\[
                 \sum_{0\le i\le a,\ 2i<p}\binom ai 2^i .        \tag{11}
\]
Here the image-generator argument is as in [boundary cycles,
Section 3](boundary-cycles.md). In particular it is \(3^a\) for
\(p>2a\). The rational rank is also \(3^a\).

**Proposition 7.** Suppose \(s\) choices of reference vectors
in (9) recover this entire table linearly using arbitrary scalar
weights on the terms through order \(d\) per choice. Even allowing
one weight for every subset of positions, at \(p>2a\) or over
the rationals they must satisfy
\[
                 s\sum_{j=0}^d\binom{2a}j\ \ge\ 3^a.             \tag{12}
\]
Indeed for a fixed subset the product in (9) is a function of
the row string times a function of the column string. Its inner
dimension is at most one. Concatenating the factorizations proves
the claim. The proof permits arbitrary scalar reference vectors
with unit first coordinate over the binary ring, and even global
linear mixing of all the low orders. In particular \(d=o(a)\)
requires \(s\ge 2^{(\log_2 3-o(1))a}\). This concerns the open
table. In (4) closing the returns identifies the columns with a
permutation of the rows, and only one sum is required.

## 6. An exact obstruction after closing the returns

One can go further for (4). Use \(a\) cells with four sites each.
Inside each cell \(\sigma\) transposes the first two sites and the last
two. The first pair sends its returns to the last pair in order or in
reverse order according to a bit \(u_i\). The last pair sends its returns
to the first pair with an independent order bit \(v_i\). Use the second
return permutation \(\tau\) of [boundary cycles, Theorem 4](boundary-cycles.md)
to join all the cells in a single cycle. It uses real direct wires.
The SAT incidence graph is connected because the blocks are internally
connected, the first forward edges pair the blocks and the \(\tau\)
wires connect the pairs. The scalar is independent of \(\tau\) since
that output of \(B\) contributes a constant unary. Thus \(\tau\) can
even be chosen arbitrarily subject to connecting the components.

**Theorem 8.** On these connected SAT formulas take the scalar after
all bits are summed. As a matrix indexed by \((u,v)\) it is
\[
 Z(u,v)=K^{\otimes a}_{u,v},\qquad
 K=\begin{pmatrix}
 370794877681&370770377681\\
 370770377681&370794877681
 \end{pmatrix}.                                                   \tag{13}
\]
It has full inner dimension \(2^a\) at every \(p>6a\).
For **every** order \(j<2a=n/2\), the corresponding matrix of
coefficients \([t^j]P_{u,v}(t)\) has zero alternating sum over both
input strings. Even an arbitrary linear combination of these orders,
with coefficients independent of the switches, fails at the target
precision. The actual alternating sum of \(Z\) is
\(49000000^a\), of binary valuation \(6a\).

**Proof.** For one cell sum the sixteen assignments \(x,y,z,w\).
At switch values \(i,j\) multiply
\[
 G(x,y,(z,w)_i)G(y,x,(w,z)_i)
 G(z,w,(x,y)_j)G(w,z,(y,x)_j)
\]
and divide the sum by \(81\). This gives (13). Its first Smith
valuation is zero, and its determinant is \(18168348756369000000\),
of valuation six. Tensoring gives the stated width. The signed
sum on one cell is twice the difference \(24500000\), and cells
multiply. Alternatively, reversing the two return wires acts by
minus one on the antisymmetric state of a pair. In the table \(T\)
above this state has eigenvalue \(-31500\), so the difference of
the two traces after two passages and division by 81 is
\(2\cdot31500^2/81=24500000\).

For a term with specified marked positions in (4), the product of
the unmarked \(B\)'s from any completely unmarked pair is invariant
under swapping its two destinations. Each switch with no marked
position in its pair is invisible to that term. Fewer than \(2a\)
marks leave at least one invisible switch and therefore give zero
alternating sum, even as integers. This argument applies to arbitrary
weights on individual marked subsets as long as they are independent
of the switches. The actual alternating sum is nonzero modulo \(2^p\)
for \(p>6a\). Multiplication by \(501^n\) does not affect this.
This proves the obstruction at counting precision \(12n+1\).

In fact the degree in a cell is at most two by Theorem 4, so the
entire alternating sum is in the last possible degree of this
family. For a
single cell the polynomial depends only on \(u_i\oplus v_i\), by
swapping the names of one pair. The difference between the two
polynomials is exactly \(501^4\cdot24500000\,t^2\). Consequently
the \(a\)-cell polynomial counts mismatched pairs and a nonlinear
algorithm can already recover that count from order two over the
integers, since the common constant is nonzero. More explicitly let
\(P_0(t)=c+lt+bt^2\) be the single-cell polynomial at aligned
switches and \(\Delta=501^4\cdot24500000\). If \(k\) cells
are mismatched then
\[
 [t^2]P=(ab-k\Delta)c^{a-1}+\binom a2 l^2c^{a-2},
\]
with the last term omitted for \(a=1\). Subtract and divide in
the integers to find \(k\), then compute \(K_{00}^{a-k}K_{01}^k\).
The distinction is material here.
The obstruction concerns uniform linear recovery after taking the
scalar, even on a family with an elementary exact nonlinear solution.

### A long connected return cycle defeats even nonlinear prefix recovery

**Theorem 9.** Take \(m\ge2\) pairs, \(n=2m\), and let \(\sigma\)
swap each pair. The two returns of each pair go to the next pair
in a cycle, either straight or crossed. The remaining direct
permutation \(\tau\) is arbitrary. The network after eliminating
\(\tau\) is still connected. Write \(e\) for the parity of the
number of crossed pairs. Then
\[
      P_{e=0}(t)-P_{e=1}(t)=2\big(-31500\cdot167^2\,t\big)^m,
      \qquad Z_0-Z_1=2(-3500)^m .                               \tag{14}
\]
In particular every coefficient below \(n/2\) agrees over the
integers, and the difference of counts has valuation \(2m+1\).
No function of just this prefix and the size, even nonlinear,
recovers the count for both inputs at counting precision.

**Proof.** Write \(g_t=A_{ab}B_c+t c C_{ab}\). Form \(T(t)\)
as for (11), using \(g_t\) in place of \(G\), and let \(S\) swap
the two bits of a pair. Simultaneous exchange gives \(ST(t)=T(t)S\).
The closed sum is \(\operatorname{tr}(T(t)^m S^e)\). The negative
eigenspace of \(S\) over the rationals is spanned by the difference
of states 01 and 10. There \(T(t)\) acts by
\[
    167(4855\cdot(-504)-1595\cdot1764)t=-31500\cdot167^2\,t.
\]
Taking the trace difference kills the three-dimensional symmetric
space, proving (14). A double mark forces both next bits one,
so its successor has no mark. Distinct double marks force
distinct unmarked successors, hence the degree is at most \(m\).
Formula (14) locates the missing information in the last possible term.

The missing bit can be read directly from the wiring. Group all
pairs connected in this way into return cycles of lengths \(m_i\).
At \(t=1\) use the original \(T\) from (11). The symmetric trace
is \(\operatorname{tr}(T^{m_i})-(-31500)^{m_i}\).
Add \((-1)^{e_i}(-31500)^{m_i}\) to each symmetric trace, multiply
the answers and divide by \(3^n\). Thus one parity per cycle
fully accounts for the twists, with integer arithmetic and
polynomial time. Internal swap positions need never be enumerated.
In particular the \(a\)-cell result is the length-two case repeated.

## 7. Two sheets over arbitrary wiring

The long cycle only has one twist parity. For a branching version
take any base graph \(Q\) with \(b\ge1\) factors, \(b\) variables,
and three colored matchings. Double every vertex. Give each edge
its own twist bit \(t_e\), swapping the two sheets of that wire
exactly when the bit is one. In this section \(t\) is this vector,
not the scalar interpolation variable. Each lifted matching is
still a bijection. Relabel the variables to make the matching of
color 2 the identity. This is an actual direct-return instance
with \(n=2b\) and \(24b\) original variables. Let \(Z(t)\) be its
count. Write \(t_*\) for the indicator of all color-2 edges,
and \(\mathcal C\) for the binary cycle space of \(Q\). Parallel
edges remain distinct.

**Theorem 10.** For every such base there are strictly positive
**integers** \(w_J\) such that
\[
 Z(t_*+t)=\sum_{J\in\mathcal C}w_J(-1)^{t\cdot J}.               \tag{15}
\]
All \(2^{b+c(Q)}\) coefficients survive modulo \(2^{24b+1}\),
where \(c(Q)\) counts connected components. If \(v(J)\) is the
number of variable vertices touched, then \(2^{v(J)}\mid w_J\).
At \(v(J)=b\) this valuation is exact. In particular the maximizing
twists are **exactly** \(t_*\) plus the cut space. For a connected
base this gives \(b+1\) sufficient linear summary bits for the twists,
and any binary linear summary determining the count for all twists
needs at least \(b+1\) bits, even with arbitrary nonlinear decoding.

**Proof.** A variable pair takes one of three types, both zero,
both one, or different. In the last case give it an orientation
bit specifying which sheet carries one. At a factor let \(D\) be
the mask of the differing incident pairs, \(a\) the mask of
the common ones, and \(i\) its first sheet's input. Its two-sheet
weight is \(G_iG_{i\oplus D}\). The Fourier coefficients on the
differing inputs are
\[
 h(D,J,a)=2^{-|D|}\sum_{i:\ i\setminus D=a}
        G_iG_{i\oplus D}(-1)^{|i\cap J|},\qquad J\subseteq D.      \tag{16}
\]
Here mask sizes are popcounts. Complementation in \(D\) kills odd
\(J\). For \(J=0\) the weights are positive, manifestly integral
for \(|D|\le1\). The remaining entries, in increasing order of the
allowed common mask \(a\), are

| \(D\) | \(J=0\) | \(J=3\) | \(J=5\) | \(J=6\) |
|---|---|---|---|---|
| 3 | 1077802, 791200 | 9702, 6300 | | |
| 5 | 348128, 2449550 | | -2772, -22050 | |
| 6 | 7706600, 110648 | | | -37125, -648 |
| 7 | 923495 | 7875 | -7875 | -4995 |

The sign is negative precisely when the selected mask contains
color 2, so translation by \(t_*\) removes every negative local
sign. Multiply the expansions and sum the orientation bits. Each
differing variable contributes two for even selected degree, zero
otherwise, including repeated incidences. This imposes the variable
half of the cycle condition, with the factor half already imposed
by (16). With \(D_v\) denoting the set of differing variables we get
\[
  9^b w_J=\sum_{\text{types with }D_v\supseteq V_{\rm var}(J)}
      2^{|D_v|}\prod_{f}|h(D_f,J_f,a_f)|.
\]
Every \(J\) occurs because the all-different type works and all its
allowed entries are nonzero. If every variable is touched then this
is the only type. Each factor also has selected degree two by
counting edges, so the last row of the table gives an odd product.
This proves the valuation claims after division by the odd \(9^b\).
For integrality, Fourier inversion of integer counts expresses
\(w_J\) with denominator dividing \(2^{3b}\), coprime to \(9^b\).
Positivity and evaluation at zero give
\(w_J\le\sum_J w_J=Z(t_*)\le 2^{24b}\).

A twist difference orthogonal to the cycle space preserves all
terms. Otherwise at least one positive coefficient changes sign
at the maximum, causing a strict drop. The orthogonal space is
the span of vertex stars, of dimension \(2b-c(Q)\), by the
incidence matrix and constancy of a null vector on each component.
This gives the stated dimensions. A summary map must have kernel
inside this space by comparison at the maximum. Conversely, parities
against a cycle basis determine (15). The exact counts remain
distinct at counting precision whenever they differ as integers.
The argument uses ordinary integer coefficients, with no Fourier
inversion by an even denominator inside a residue ring. \(\square\)

For fixed \(Q\), the conclusion is about **linear bits describing
the wiring**. It does not charge time for reading those bits.
In fact \(Z(0)\) itself is the square of the one-sheet count,
so even a trivial twist vector can leave a substantial contraction.
Formula (15) identifies a precise target for joint evaluation
without listing the coefficients.

### A weighted permanent for the whole top support

**Theorem 11.** Sum the terms of (15) with \(v(J)=b\). Give an
edge of color 0, 1 or 2 the weight \(a_e=555,875,875\), respectively.
Form the \(b\times b\) matrix \(M_t\) of the three matchings, adding
the parallel edge weights \((-1)^{t_e}a_e\). The answer is exactly
\[
              2^b(-1)^{|t|}\operatorname{per}(M_t).             \tag{17}
\]
More generally all the layers \(v(J)=b-j,\ 0\le j\le d\), each
after dividing by \(2^{b-j}\) modulo \(2^h\), can be evaluated in
polynomial space in time
\[
   2^{O(d\log(2+b/d)+h\log(2+b/h))}\operatorname{poly}(b)
   \quad(0\le d\le b,\ 1\le h\le b),                            \tag{18}
\]
with zero for the first term at \(d=0\).

**Proof.** At full support the omitted edges form a perfect
matching. By the last row of (16), the absolute factors divided by
nine are just \(a_e\) at the omitted colors. The signs on selected
edges are the all-edge sign times the omitted-edge signs, giving (17).
For a lower layer choose exactly \(j\) unused variables and \(j\)
unused factors. Choose one of three types at every unused variable,
with all other variables different. All edges incident to unused
vertices are omitted. At a used vertex with two or more forced
omissions reject. One forced omission settles the local choice.
The remaining unsettled used vertices require exactly one omission
each **between unsettled vertices**. Their omitted edges form a
perfect matching and conversely each such matching works.

For a settled or unused factor use its fixed absolute entry of (16).
For an unsettled factor put the absolute entry corresponding to
each candidate omitted edge on that edge. Multiply by the twist
sign of the omitted edge. Include the fixed signs of all already
omitted edges once and the all-edge sign. After division by
\(2^{b-j}\) the remaining orientation multiplier is two per unused
variable of different type. Divide by the unit \(9^b\). The same
unsigned weighted matching algorithm as in Theorem 3 proves (18)
after accounting for \(\binom bj^2 3^j\) guesses. No aggregation
over independent layer choices at the two endpoints is used.

There is a sharp limitation on discarding this support at higher
precision. Modulo two \(M_t\) is the ordinary incidence between the
two shores, with all parallel multiplicities, and the permanent
equals the determinant. Thus the valuation of (17) is exactly \(b\)
for **all** twists whenever this matrix is nonsingular modulo two.
For example, take two identical matchings and the third a cyclic
shift. In fact **the whole signed layer is nonzero for every
base and every twist**. Modulo seven, both 875 weights vanish
while 555 is a unit. The unique all-color-0 matching survives.
Even if two equal-weight parallel edges cancel exactly, this matching
remains. The layer has absolute value at most \(2^b(555+875+875)^b\)
by ignoring collisions of columns and forgetting signs. Hence it
is nonzero also at counting precision. This is a statement about
the combined layer, stronger here than survival of individual terms.

### A second precision parameter for all supports

In (16) both columns that select color 0 are divisible by seven.
Consequently if \(r(J)\) is the number of selected color-0 edges,
\[
                2^{v(J)}7^{r(J)}\mid w_J .                     \tag{19}
\]
In particular modulo \(7^h\) only sets with fewer than \(h\) such
edges matter, even if they touch the entire graph. A simple bound
on the number of candidate sets is \(2^l\sum_{i<h}\binom bi\)
where \(l\) is the number of alternating cycles on colors 1 and 2.
Prescribing color 0 leaves a prescribed parity at each vertex of
each cycle, with either zero or two completions per cycle. This
count alone does not include the cost of evaluating \(w_J\).

There is a direct way to sum **all** supports modulo \(7^h\)
that also works without a two-sheet structure. Both nonzero entries
of \(C\) in (4) are divisible by seven and 501 is a unit there.
Use Proposition 6 with \(d=h-1\) for \(1\le h\le n\), and reduce
the integer result modulo \(7^h\). Even more, the whole degree
\(j\) coefficient has the uniform divisibility
\[
        2^{2j+\max(0,2j-n)}
        7^{j+\max(0,2j-n)}\ \mid\ [t^j]P .                     \tag{20}
\]
Indeed the two marked types have valuations \((2,2)\) and \((3,1)\)
at primes 2 and 7. There are equally many changes 01 and 10 along
the forward permutation. Each type of mark uses a different change
of its direction, and the number of changes in either direction
is at most the number of zeros \(n-w\le n-j\). At least
\(\max(0,2j-n)\) marks of **each** type are therefore necessary.
This proves (20). For \(3\mid n\) the powers at \(j=2n/3\)
are sharp on opposite shifts with three covers, by (5). In that
case the cover equation on a consecutive triple forces period three.
In particular the low-order computation at common reference 00
gives a simultaneous residue of \(Z\) modulo \(28^h\) by retaining
degrees below \(h\). This uses the inverse of \(501^n\) modulo
\(28^h\). A larger modulus by a constant factor in bit length still
leaves a linear precision requirement for full counting.

## 8. Checks and scope

Run from the research directory:

    python -B experiments/loop_interaction.py
    python -B experiments/return_defects.py
    python -B experiments/return_twists.py

The [cycle record](../results/loop_interaction.json) compares (2) with
the raw color sum and original assignment sum on 624 small instances
at \(12n+1\) bits and checks three truncations. For \(K_4,K_{3,3}\)
as roots it also compares (3) at one to three bits with enumeration of
all intact-cycle states. The tests use direct perfect matching recursion
to check the completion multiplier, leaving the asymptotic Pfaffian
calculation to the proof. The [integer record](../results/return_defects.json)
compares (4) and syndrome extraction on 647 small examples, checking
the scalar against the separate latent transfer calculation. It
also builds cycle products using only marked positions for both the
common and mixed references, and checks the Smith valuations of the
first four powers directly by elimination. On two
96-site examples only the top two coefficients are computed. The planted
one has nullity 3 and three covers, the other has nullity 1 and zero
at both degrees. It additionally checks the 20 switch settings at
one and two cells with the independent SAT transfers, recovering
the actual count from the second coefficient. The [twist
record](../results/return_twists.json) checks (14) for \(2\le m\le6\)
and compares (16) and the Walsh transform of all 18,696 twist
settings across the 41 base permutations with \(b\le3\) after
normalization of one matching. The 812 nonzero coefficients include
399 with full variable support. We also compare 632 signed layer
evaluations with a separate reduction to small permanents, and check
the nonzero mod-seven residue of (17) on every twist. Source hashes
accompany the output.

The algorithms still have an extensive middle range. In particular (8)
only removes the top strip. At the actual count the signed coefficients
must be summed with unit weight. Nor does a short binary band in (3)
give all higher digits by division. No general improved worst-case
exponent follows yet. These proofs have finite checks, separate from
the Lean project for the representation theorem.
