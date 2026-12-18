# A simultaneous 2-adic and 5-adic loop expansion on the SAT boundary

This research note continues [boundary cycles](boundary-cycles.md),
equations (8) and (9). We use its direct-return blocks and allow
arbitrary permutations, including repeated incidences. We work at
the actual count, without a deformation. The calculations below are
mathematical proofs with separate finite checks.

## 1. An exact change of weights

Write \(\sigma=\pi^{-1}\). There are \(n\) factor vertices and
\(n\) variable vertices, joined by three perfect matchings. At factor
\(j\) the bits \(a,b,c\) come from \(j,\sigma(j),\rho(j)\)
respectively. Use colors 2, 1, 0 in that order. The color number is
also the bit position in the mask \(4a+2b+c\). The original SAT
count is \(3^{-n}\sum_x\prod_j G(x_j,x_{\sigma(j)},x_{\rho(j)})\),
where
\[
 G=(1837,220,4855,592,1595,188,4175,500).
\]
Each assignment has equally many ones in all three positions. Thus
replacing \(G\) by \(H(a,b,c)=5^{2c-a-b}G(a,b,c)\) preserves each
global term, including those with coincident variables. The new table
is integral:
\[
 H=(1837,5500,971,2960,319,940,167,500).
\]
In particular \(H\) is divisible by 20 whenever \(c=1\).
Equivalently the sum for \(3^n Z\) is a polynomial at 20 with
positive integer coefficients obtained from
\((1837,275,971,148,319,47,167,25)\) by marking the number of ones.
Consequently the two precision algorithms of Section 7 of boundary
cycles compute \(Z\bmod 20^h\) by retaining supports of size below
\(h\). Use modulus \(20^h\) for the final reduction after exact
coefficient arithmetic and invert \(3^n\). For the digit algorithm
one can count the retained integer sum in binary and reduce only at
the end. This gives \(2h\) binary and \(h\) quinary digits in the
same computation.

## 2. A basis in which loose ends vanish

Fix \(m=20^h\). All divisions in this section are by units modulo
\(m\). Define three numbers \(r_i\), with \(r_0\equiv0\bmod20\)
and \(r_1,r_2\) units. Set \(v_i=\prod_{j\ne i}r_j\).
Define the iteration \(r'_i=N_i/D_i\) with
\[
 (D_i,N_i)_b=\sum_{x:x_i=b} H(x)\prod_{j\ne i}v_j^{x_j},
 \qquad b=0,1 .
\]
For \(i=0\) the denominator is \(1837\bmod20\) and the numerator
vanishes modulo 20. At \(i=1,2\) the terms with \(c=1\) vanish
modulo 20, and the other non-fixed position among \(a,b\) must
be zero modulo the weight filter. Thus the denominators are
\(1837\bmod20\) and the numerators are \(971,319\bmod20\).
All denominators are units. In fact the output residues are
\((0,3,7)\bmod20\).

**Lemma 1.** Starting from \((0,1,1)\), at most \(2h+1\) iterations
suffice to obtain the unique fixed point in this domain.

If two inputs agree modulo \(20^k\), their first output coordinates
agree modulo \(20^{k+1}\): every varying term for \(i=0\) uses
\(v_1,v_2\), and the entire numerator already contains a factor
20. All other output differences are divisible by \(20^k\).
At the next step the differences of \(v_1,v_2\) are divisible by
\(20^{k+1}\) since each contains \(r_0\). Every term involving
\(v_0\) has \(c=1\) and hence gains a factor 20 too. This proves
the two-step contraction and both claims.

At this fixed point put \(D=1+r_0r_1r_2\), a unit. On each incidence
of color \(i\) insert the following identity across its two ends:
\[
 I_2=D^{-1}
 \begin{pmatrix}1&-r_i\\v_i&1\end{pmatrix}
 \begin{pmatrix}1&r_i\\-v_i&1\end{pmatrix}.
\]
The new shared bit selects one of the two columns and the corresponding
row. For a set \(S\) of selected colors the resulting local weights
on the factor and equality sides are
\[
 F_S=\sum_{x}H(x)\prod_{i\notin S}v_i^{x_i}
                  \prod_{i\in S}(-r_i)^{1-x_i},\qquad
 Q_S=\prod_{i\in S}(-v_i)+\prod_{i\notin S}r_i .
\]
An empty product is one. We have \(Q_\emptyset=D\), and
\(F_\emptyset\equiv1837\bmod20\). **All six singleton weights
vanish** by the fixed point and the definition of \(v_i\).
Put \(f_S=F_S/F_\emptyset,\ q_S=Q_S/D,\ \beta=F_\emptyset/(3D^2)\).
Then
\[
 Z=\beta^n\sum_{A\subseteq E}\prod_j f_{A(j)}
                              \prod_i q_{A(i)}\pmod m.           \tag{1}
\]
Here \(A(j),A(i)\) select the incident colors at the respective
factor and variable vertices. Only the empty set and subgraphs
of minimum active degree at least two contribute. No edges were
identified, including parallel ones. In particular (1) uses an
invertible two-state basis on every wire before imposing cancellation.

## 3. Exact costs including branches

The fixed point modulo \(20^6=64000000\) is
\((49781500,39672363,29572507)\). Direct substitution gives
\[
\begin{array}{c|rrrrr}
 S&0&3&5&6&7\\\hline
 F_S&42948337&23256460&51962440&62661850&56299060\\
 Q_S&59041501&17613007&19736863&18031500&29750001\\
 \nu_2(F_S)&0&2&3&1&2\\
 \nu_2(Q_S)&0&0&0&2&0\\
 \nu_5(F_S)&0&1&1&2&1\\
 \nu_5(Q_S)&0&0&0&3&0
\end{array}
\]
Also \(\beta=42575779\bmod 20^6\). These finite tests of small
integers determine all displayed valuations at every higher precision
by uniqueness under reduction. For lower precisions use the same
valuations before truncating.

**Theorem 2.** Let \(t,s\) be the numbers of active factor and
variable vertices, and \(m_i\) the selected counts in color \(i\).
For a term of (1) without singleton vertices its exact valuations are
\[
  b_2=2t+2s-m_0-m_1,\qquad b_5=2t+3s-4m_0.                  \tag{2}
\]
Indeed mask 6 occurs \(t-m_0\) and \(s-m_0\) times, and mask 5
occurs \(t-m_1\) times on the factor side. Insert these counts
in the table. Since each \(m_i\le\min(t,s)\),
\[
     b_2\ge 2\max(t,s),\qquad b_5\ge\max(t,s).
\]
Thus either side reaching \(h\) active vertices kills the term
modulo \(20^h\). For a fixed \(n\), (2) also shows \(b_2\le3n\):
the edge count is at least \(2\max(t,s)\) and
\(m_2\le\min(t,s)\). In particular a termwise binary filter
alone cannot remove any of these subgraphs at \(12n+1\) bits.

## 4. The first interval can be evaluated by matrix traces

Let the girth of the bipartite incidence multigraph be \(2g\), counting
two parallel edges as a cycle. For mask \(S=3,5,6,7\) define
\(\lambda_S=f_S q_S\). Each is divisible by 20, with
\((\lambda_3,\lambda_5,\lambda_6,\lambda_7)/20=(13,18,10,9)\bmod20\).
Every simple cycle of length \(2l\) has the same multiset of masks
on the two sides: on either side color \(i\) is missing \(l-m_i\)
times. Its normalized weight is the product of the \(\lambda_S\)
over its factor vertices.

**Theorem 3.** Always \(Z=\beta^n\bmod20^g\). If \(g\ge2\), put
\(H_*=\lceil(3g-1)/2\rceil\). For every \(h\le H_*\),
\[
 Z=\beta^n\left(1+\sum_{g\le l<h}
                      \frac{\operatorname{tr}(B^{2l})}{4l}\right)
                                                   \pmod{20^h}, \tag{3}
\]
where \(B\) is the directed nonbacktracking edge matrix. A transition
into a new edge at a vertex has weight \(f_S\) or \(q_S\) according
to that vertex's side, with \(S\) the two edge colors. Immediate
reversal is excluded, including the last-to-first transition.
All permutations are allowed. The formula takes polynomial time.

To prove this, a nonempty allowed support contains a cycle. A support
with two disjoint cycles has at least \(4g\) vertices. Two intersecting
distinct cycles give either a vertex of degree at least four or three
internally disjoint paths between two vertices: take a maximal segment
off one cycle with distinct endpoints on that cycle. In the latter
case each pair of path lengths sums to at least \(2g\), so the union
has at least \(3g-1\) vertices. A graph of minimum degree two with
just one cycle is that cycle. This proves the cutoff using (2).
At length below \(4g\), a closed cyclically nonbacktracking walk is
simple: a repeated vertex separates two positive closed subwalks
each containing a cycle. The trace counts each simple cycle \(4l\)
times. For exact division, lift all entries to ordinary integer
representatives at the requested modulus, take the integer trace and
divide before reducing. Every pointed traversal of the same cycle
uses the same product of representatives. Intermediate bit lengths
are polynomial. This also computes the first correction at \(h=g+1\)
for \(g\ge3\).

For \(g=1\), through \(h=2\) the only possible nonempty supports are
parallel pairs or triples at a single pair of vertices. Include the
pair corrections and add \(\lambda_7\) for each triple. At \(g=2\)
and \(h=3\) the size argument still excludes branches, since
\(t+s\le4<3g-1\).

## 5. A full-color sum and its exact binary cost

Fix the selected wires on colors 0 and 1, and sum color 2 completely.
This takes a product of local sums, since color 2 is the identity
matching. If \(i,j\in\{0,1,2,3\}\) are the two masks at the ends
of a color-2 wire, the normalized local matrix is
\[
             L_{ij}=f_i q_j+f_{i+4}q_{j+4}.
\]
Its binary and quinary cost matrices, by the same fixed point, are
\[
 \begin{pmatrix}0&\infty&\infty&0\\
 \infty&3&5&3\\\infty&1&3&1\\2&2&4&3\end{pmatrix},
 \qquad
 \begin{pmatrix}0&\infty&\infty&0\\
 \infty&1&4&1\\\infty&2&5&2\\1&1&4&1\end{pmatrix}.
\]
In particular entry \(33\) is the sum of two terms of binary cost 2
and has cost 3. If \(z\) wires see \(33\), summing their \(2^z\)
choices gains **exactly** \(z\) bits over the best single term.
All other nonzero entries have just one nonzero summand. This holds
before reducing precision and for every permutation.

There is a useful second interpretation. On choosing both colors
everywhere, the normalized partial sum is \((\lambda_3+\lambda_7)^n\),
of valuation exactly \(3n\). Thus even an extensive simultaneous
cancellation leaves a nonzero term at counting precision. Conversely,
all these \(2^n\) summands are gone at any precision through \(3n\).
Other choices may still contribute at those precisions.

## 6. A band at **every** active size with arbitrary permutations

Mark the number \(k=t+s\) of active vertices on both shores in (1).
Write \(C_k\) for the normalized sum at this size, so
\(Z=\beta^n\sum_{k=0}^{2n} C_k\). All binary divisions in the
following definitions mean exact removal of a known factor before
reduction. Equivalently work first with the compatible fixed points
at all precisions. Set \(D_k=2^{-k}C_k\), integral by (2).

For a fixed pattern of colors 0 and 1, mark its occupied vertices
by \(u_v=1\) when at least one of those two edges is selected.
This is exactly the active set for every nonzero completion:
a lone color 2 is forbidden. A singleton among the first two colors
forces selection of its color-2 partner edge. An unoccupied vertex
forbids that selection. A vertex with both colors allows either.
Conflicting requirements give weight zero. Write \(b\) for the
number of vertices having just one of colors 0,1, and \(z\) for
the number of color-2 edges seeing both colors at both ends.

**Theorem 4 (binary excess).** For every compatible pattern the
completed product, after division by \(2^k\), has exact valuation
\[
                    e=b/2+z .                                  \tag{4}
\]
Indeed \(2(m_0+m_1)=2k-b\). Apply (2) and the extra \(z\)
from Section 5. In particular \(b\) is even. This formula also
counts the changes of the edge-bit string around the alternating
cycles of colors 0 and 1: every change occurs at a singleton.

**Theorem 5 (the first bit).** Make one vertex per alternating
cycle and add one undirected edge for every color-2 link between
the corresponding cycles. Keep loops. Assign to a cycle vertex
weight \(d\) equal to its number of factor vertices. Then
\[
    \sum_k (D_k\bmod2)X^k
       =\sum_{I\ {\rm independent}} X^{2\sum_{i\in I}d_i}
                                                \quad\text{over }\mathbb F_2 .
                                                               \tag{5}
\]
Indeed \(b=0\) means choosing entire cycles, and \(z=0\) imposes
exactly independence. Every surviving normalized product is odd.
This proves the identity also in the presence of loops.

This graph is quite general. Given any undirected multigraph with
all degrees positive and even, orient an Euler tour in each component.
At a vertex of degree \(2d\) install a length-\(2d\) alternating
cycle, allowing parallel edges when \(d=1\). Bijection of outgoing
and incoming half-edges to its factor and variable ports respectively
realizes the oriented edges by the third perfect matching. Relabel
variables to make the third matching the identity. In particular
every simple four-regular graph occurs, with four active vertices
per selected cycle. This is an exact encoding in the marked band.
The scalar at the actual count does not expose those coefficients
independently.

### An algorithm for the whole band

Let \(c\) be the number of alternating cycles. For \(1\le h\le n\)
one can compute **all** \(D_k\bmod 2^h\) using polynomial space
and time with base-two logarithm at most
\[
 O\left( c+\min\left\{h\log(2+n/h),\,
       n^{7/8}+\sqrt{nh}/(\log n)^{1/4}\right\}\right).        \tag{6}
\]
For the second bound one may always fall back to the ordinary
linear-size contraction using the source solver. The result concerns
precision \(k+h\) at layer \(k\). It includes \(k\) proportional to
\(n\), without any requirement on the commutation of the permutations.

First, a direct code consists of one initial bit per cycle and at
most \(2h-2\) transition locations by (4). Reject an odd number of
changes on any cycle. Decode uniquely and use the local matrix
\(L\), accumulating by \(k\). Work modulo \(2^{2n+h}\) before
division by \(2^k\). This proves the first bound.

For the second, split each full alternating cycle into consecutive
intervals of length at most \(m\), giving at most \(2n/m+c\) intervals.
Enumerate one initial edge bit and a flag per interval. A clean
interval has no change and its internal bits are now fixed. A dirty
one must have at least one change, so we accept at most \(2h-2\)
dirty intervals. Test the last outgoing bit against the next initial
bit also on short cycles. There are \(O(hm)\) vertices in dirty
intervals. Place the local \(L\) factors with both ends clean into
a scalar product. One clean endpoint gives a unary or single-site
factor at the other endpoint. For the remaining path segments, a
constant-state flag suffices to check the existence of a change in
each dirty interval. Mark the active sizes at the vertices by a
formal variable and multiply the concentrated clean contribution
back once. Every assignment of small excess is counted exactly once.
Assignments with too many transitions but few dirty intervals may
also be included, since their normalized contribution vanishes.

The resulting tensor network has \(O(\min(n,hm))\) Boolean wires
and constant degree, up to constant-size encodings. To avoid carrying
precision into the solver, batch \(O(\sqrt n)\) vertices per bin,
enumerate one active degree and one binary digit per bin, and use
the Boolean solver with scale \(C(\min(n,hm)+n^{7/8})\), as in
Section 5 of boundary cycles. This handles the full marking and
precision in polynomial space, with exponent
\(O(n^{7/8}+hm/\sqrt{\log n})\) plus the guessed flags and bits.
Choosing \(m=\lceil\sqrt{n/h}(\log n)^{1/4}\rceil\) proves (6).
Thus the target includes the whole band through
\(h=O(n/(\log n)^{3/5})\) if \(c=O(n/(\log n)^{11/20})\).
Merely encoding transition positions does not automatically save
a further square root of the logarithm: their decoded plateaux may
touch a linear number of different color-2 partners.

## 7. The dense end has a second cancellation

Write \(w\) for the number of color-2 pairs with *two* singleton
endpoints, and \(o\) for the number with two unoccupied endpoints.
A singleton opposite an unoccupied endpoint is forbidden. Counting
the five possible unordered pairs of endpoint types gives
\[
           2e=k-n+z+w+o.                                     \tag{7}
\]
Indeed the type pairs (double,double), (single,single), (empty,empty)
contribute one each to \(2e-k+n\), and the remaining two types
contribute zero. In particular
\[
                 \nu_2(C_k)\ge k+\max(0,\lceil(k-n)/2\rceil).
\]
There is more information on the face \(z+w+o=0\). Contract all
color-2 edges to sites. The complement of the selected edges of
colors 0 and 1 has degree one or two at each site. In the degree-two
case the two edges must both enter or both leave (the two ends of
the site are an empty and a double). Thus in the fully occupied
case \(k=2n\) it is a perfect matching in the multigraph consisting
of the two permutations \(\rho,\sigma\) with directions forgotten.
Loops cannot be in such a matching, and parallel edges are distinct.
Conversely every perfect matching gives a legal pattern with
\(e=n/2\).

**Theorem 6.** At full occupancy,
\[
                         \nu_2(C_{2n})\ge
                           2n+\lfloor n/2\rfloor+1 .            \tag{8}
\]
For odd \(n\) this follows from (7). For even \(n\), divide the
minimum-cost terms by \(2^{2n+n/2}\). Each is odd. Their sum modulo
two is the determinant of the adjacency matrix over \(\mathbb F_2\)
with parallel edge counts and zero diagonal. The determinant expansion
pairs cycles longer than two with their reversals, leaving exactly
perfect matchings modulo two. The matrix kills the all-ones vector,
since all degrees are four and removing loops changes degrees by
two. Thus the sum is even. This gain is sharp for \(n=4\) with
\(\sigma=(1,2,3,0),\rho=(0,1,2,3)\) in zero-based image notation.

### A whole band at full occupancy, with no restriction on cycle count

For \(k=2n\), pattern edges omitted from colors 0,1 must form a
matching on the *original* bipartite cycles: neither endpoint may
lose both edges. On the contracted sites let \(S\) be those with
no omission and \(T\) those with both an incoming and an outgoing
omission, counting loops as both. These sets have sizes \(z,w\).
All others have exactly one omission. Thus (7) becomes
\[
               \nu_2(\text{completed product})
                          =(5n+|S|+|T|)/2 .
\]
To compute \(C_{2n}\bmod 2^{\lceil5n/2\rceil+h}\), only choices
with \(|S|+|T|\le2h\) need be considered.

For each special site in \(S\cup T\), guess the local omissions,
checking all duplicated prescriptions, excluding empty endpoints
and keeping exactly those patterns compatible with the specification.
Remove these sites and all incident edges, fixing the opposite
half of each edge. Ordinary sites already covered by an omission
must have no further omission and can be removed as well. The
remaining sites are covered by a perfect matching, with loops
discarded. Give an available edge the product of its two normalized
site weights for that choice (divide each nonzero \(L_{ij}\) by
its exact power of two). Sum the weights of the parallel edges.
All removed sites have fixed normalized weights. The global power
of two is the same for every completion, so only \(h+1\) bits of
the unsigned perfect matching sum are needed. Compute the normalized
weights with five guard bits for the division. The odd divisors
in (1) are units; one may work with messages modulo \(20^{h+6}\).

The small-precision matching recurrence in
[sign jets, Section 6](sign-jets.md) now yields polynomial space
and time \(2^{O(h\log(2+n/h))}\operatorname{poly}(n)\), including
the exceptional sets and local choices. For polynomial space, the
small unsigned matching sums on \(O(h)\) vertices can be obtained
by inclusion-exclusion over vertex sets in the power of the edge
sum, then exact integer division by the factorial of half the order.
The correction coefficients of that recurrence can also be computed
without a subset table: in its signed subset convolution the inverse
of the Pfaffian family is the Pfaffian family of the negated matrix.
For a fixed matching this is \((1-1)^j\) over assignments of its
\(j\) edges to the two factors, with the shuffle restoring its sign.
Thus use one convolution with this inverse, streaming the subsets.
This supplies a high-order interval even when there are linearly
many short alternating cycles.

**Corollary 7.** Put \(k=2n-j\), \(0\le j\le n\).
The same method computes
\[
 C_{2n-j}\pmod {2^{\,\lceil(5n-3j)/2\rceil+h}}
\]
in polynomial space and \(2^{O((h+j)\log(2+n/(h+j)))}\)
times polynomial work for \(1\le h\le n\).
Indeed (7) restricts \(z+w+o\le 2h\). Also at most \(j\) sites have
any empty endpoint. Fix the union of these sites with those counted
by \(z,w,o\), and their exact endpoint masks. Check that the union
is exact, the number of empty endpoints is \(j\), and that all
edges prescribed at both ends agree. Only sites with one singleton
and one double remain. They need exactly one incident omission,
so the same weighted perfect matching computation completes the proof.
The cost is \(k+(k-n+z+w+o)/2\) on every such completion. This
gives the target time simultaneously for
\(j+h=O(n/((\log n)^{11/20}\log\log n))\).

Neither this nor (6) gives the unmarked count at full precision.
For example, the dense band starts around \(5n/2\) bits, whereas
the requested final modulus can require \(12n+1\) bits. In the
middle of the range, degree-two omission sites of one direction
can occur extensively, so fixing them individually is expensive.

## 8. A simultaneous linear gain for random return wiring

**Theorem 8.** Let \(\rho,\sigma\) be independent uniform permutations.
With probability at least \(1-(n+1)2^{-n/512}\), simultaneously
for every \(k\ge n/2\),
\[
               \nu_2(C_k)\ge k+\lceil n/512\rceil .             \tag{9}
\]
This is a statement about the sampled **input**, not a choice of
permutations that can be imposed on an arbitrary problem. In
particular it does not require independence between the different
candidate patterns.

**Proof.** Relabel the variables by \(\rho^{-1}\). Colors 0,1
now have matchings identity and \(\rho^{-1}\sigma\); color 2 has
matching \(\rho^{-1}\), independently uniform conditional on the
first two. Fix an edge-bit pattern on the alternating cycles. Suppose
it can violate (9) at the level of a completed product. Then
\(b<n/256\), \(z<n/512\). There are \(k-b\) doubles in total
and their counts on the two shores differ by at most \(b/2\)
since the number of selected incidences agrees. Each shore therefore
has at least \(n(1/4-3/1024)> 63n/256\) doubles.

Let \(J\) be the number of matches between the two double sets.
For sets of sizes \(a,d\) the average of \(4^{-J}\) is at most
\((1-3d/(4n))^a\): it is the mean product of \(a\) samples without
replacement from \(d\) quarters and \(n-d\) ones. To see the bound,
averaging two entries with fixed sum cannot decrease the elementary
symmetric sum, since their joint coefficient is nonnegative.
Repeatedly average a largest and a smallest entry to reach the
constant vector in the limit. Markov's inequality gives
\[
                  \Pr(J<n/512)\le
          2^{n/256-3(63/256)^2 n/(4\ln2)}.
\]
For \(c\) alternating cycles the patterns under consideration number
at most \(2^c\,2^{2nH_2(1/512)}\), by initial bits and transition
sets. The entropy estimate follows by weighting subsets with
Bernoulli parameter \(1/512\). Furthermore \(\mathbb E 2^c=n+1\):
the cycles correspond to a uniform permutation on \(n\) letters.
Inserting a new letter into a permutation of \(i-1\) letters gives
\(i-1\) ordinary insertions and one new singleton cycle, so the
expectation is multiplied by \((i+1)/i\).
Using \(H_2(x)\le x\log_2(e/x)\), \(2/3<\ln2<7/10\), the net
exponent per site is at most
\[
  1/256+2(9+3/2)/512-3(63/256)^2/(4\cdot 7/10)<-1/512 .
\]
This controls all sizes at once. A sum of terms satisfying (9)
retains its divisibility. \(\square\)

In particular the complete scalar modulo
\(2^{\lceil n/2\rceil+\lceil n/512\rceil}\) then receives no
contribution from any \(k\ge n/2\). The lower layers still have
to be contracted; this is a precision gain, not a time bound for
all those layers.

### A deterministic certificate for a given input

Partition the vertices of each alternating cycle into consecutive
segments of length at most \(m\), without mixing cycles. Write
\(D\) for the diagonal matrix of segment sizes, \(v=D\mathbf1\),
and \(A\) for the undirected adjacency of color 2 on segments, with
loops counted twice. Suppose
\[
             A-vv^{\mathsf T}/(2n)+\delta D\succeq0.            \tag{10}
\]
For rational \(\delta\) this can be checked by exact symmetric
elimination, accepting a zero diagonal pivot only if its remaining
row is zero. The positive semidefinite test suffices; no bound on
large positive eigenvalues is needed.

Let \(x\) be the indicator of segments entirely made of doubles.
At most \(b\) segments contain a singleton. Every other segment
is wholly empty or wholly double, because its consecutive
vertices share the same edge bit. Therefore \(V=v^{\mathsf T}x\)
is at least \(k-mb\). By (10) and orthogonal removal of constants
in the \(D\)-inner product,
\[
 z\ge x^{\mathsf T}Ax/2\ge
       \tfrac12 V\big((1+\delta)V/(2n)-\delta\big).
\]
In particular if \(k\ge n/2,\ \delta\le1/5\), then either
\(b\ge n/(12m)\) or \(V\ge5n/12\), so
\[
                  e\ge \min(n/(24m),5n/480).
\]
This supplies a polynomial-time certificate of a uniform linear
gain for constant \(m\). The proof works even on very short cycles.
Failure of the certificate says nothing about the actual gain.

## 9. Verification and the remaining gap

Run `python -B experiments/loop_precision.py` from the research directory.
The [record](../results/loop_precision.json) stores the fixed point,
the actual permutations, counts and traces, tests of the collapsed
graph, and exact rational elimination pivots. The test uses the
assignment sum, a separate contraction of the two-state transfers,
the direct subgraph sum, and the matrix after summing color 2.

* All 617 pairs of permutations at sizes 1 through 4, ten larger
  seeded samples, and four examples of half-girth 3 or 4 give 631
  trace tests. The 628 full enumerations include 140,550 nonzero
  supports and 69,708 compatible two-color patterns.
* For 194 dense coefficients a separate routine fixes the exceptional
  sites, then uses direct matching recursion on the remaining graph.
  It tests the reduction without relying on the fast matching bound.
* Two samples of size 8192, each with a single alternating cycle
  and a seeded third matching, pass the matrix test at segment sizes
  256, 512 and 1024. A size-64 test with segment size four has a
  negative fourth pivot. These are certificate tests, not empirical
  estimates of the asymptotic probability in Theorem 8.

The general count needs the sum of **all** layers, including higher
digits of the dense layers and those of the middle layers. The
calculations above leave open a full-precision contraction for arbitrary
permutations of these blocks, and the transfer from this particular
eight-entry table to general compressed SAT networks. The new proofs
have not yet been checked in Lean.
