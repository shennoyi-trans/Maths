# A quadratic sum over the active inputs of a paired formula

We use the all-singleton case of [split pairs](split-pairs.md).
There are \(m\) pairs, \(P(i)=i\oplus1\) in zero-based numbering,
and a permutation \(Q\) sending each port outside its pair. Count
the assignments satisfying
\(\neg x_i\lor x_{P(i)}\lor x_{Q^{-1}i}\), with weight \(z\)
per unequal pair. Write \(Z(z)\) for this polynomial. At the
ordinary counting point all orders of the extra state in (8)
of that note enter together.

## 1. Recombining different numbers of corrections

Let \(W=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\).
The two-bit transfer \(T\) of the physical pair becomes
\[
 (W\otimes W)^{-1}T(W\otimes W)=
 \begin{pmatrix}
 2+z&-z/2&-z/2&0\\
 0&z/2&-z/2&0\\
 0&-z/2&z/2&0\\
 2-z&z/2&z/2&0
 \end{pmatrix}.                                               \tag{1}
\]
This is an identity by multiplication. Each joining wire
cancels its two changes of basis. If the extra state has
multiplier \(t\), the only altered entries are the two \(z/2\)'s
of the last row, which gain \(2(t-1)z/(z+2)\) each. At \(t=1\)
the three nonzero columns have a useful property. Once the
incoming column has weight one, all four output magnitudes agree
at every positive \(z\). Their signs form a quadratic phase.

**Theorem 1.** For \(D\subseteq[m]\) write \(A=[m]\setminus D\)
and \(k=|A|\). For \(v\in A\) introduce a bit \(x_v\) specifying
the unique active input port, 0 for the first and 1 for the second.
For each pair \(i\) define \(a_i,b_i\) as the outgoing indicators
on its first and second physical ports. If \(Q\) sends the
corresponding port to port \(j\) of pair \(v\), this indicator
is zero for \(v\in D\) and \([x_v=j]\) otherwise. All indicators
are affine functions over the binary field.

Let \(R_D=\{x:a_i=b_i\text{ for }i\in D\}\). Define
\[
 q_D(x)=\sum_{i\in A}(1+a_i+x_i(a_i+b_i))\pmod2,\qquad
 h_D(x)=\sum_{i\in D}a_i \quad\text{over the integers}.
\]
Then
\[
 Z(z)=\sum_D(z/2)^k\sum_{x\in R_D}(-1)^{q_D(x)}
               (2+z)^{|D|-h_D(x)}(2-z)^{h_D(x)} .             \tag{2}
\]
In particular the full contribution at \(D=\varnothing\) is
computable by binary elimination. It includes all possible
numbers of double outputs on that slice.

**Proof.** The zero column excludes two active input ports.
An inactive input requires equal outputs. An active input
gives a minus sign at 00, a plus at 11, and in the other two
cases a plus exactly when the output copies the chosen input.
This is the displayed phase. The variables \(x_v\) label the
physical target ports even if the two wires return to the same
pair. This proves (2). \(\square\)

For the unweighted sum over an affine solution space, eliminate
its equations and write the phase in free coordinates. When a
cross term occurs, arrange the phase as \(uv+uL+vM+R\) with
affine \(L,M\) independent of \(u,v\). Summing these bits gives
\(2(-1)^{R+LM}\). A remaining affine phase sums to zero or a
signed power of two. Equivalently on \(d\) free bits a nonzero
sum has magnitude \(2^{d-r/2}\), with \(r\) the rank of the
polar form, since each elimination takes out one hyperbolic pair.

## 2. The cost of a fixed inactive set

At each inactive input the weight in (2) is exactly
\(2+z(-1)^{a_i}\). The integer normalization
matters, since (2) has denominators.

For each \(D\) and \(S\subseteq D\) write
\[
 C(D,S)=\sum_{x\in R_D}(-1)^{q_D(x)+\sum_{i\in S}a_i}.
\]
A set of \(d_0=|D|\) equations leaves dimension at least
\(k-d_0\) when consistent. Thus all \(C(D,S)\) are multiples
of \(2^{\max(0,\lceil(k-d_0)/2\rceil)}\). We have
\[
 Z(z)=\sum_{D,S}2^{d_0-|S|-k}C(D,S) z^{k+|S|}.               \tag{3}
\]
There is a sharper description. Draw a degree-two multigraph on
the input pairs, with edge \(i\) joining the two pairs hit by
output pair \(i\). Keep a vertex for every input, including
inactive ones. Each component is a cycle with its length counted
in edges. Call a vertex live if it belongs to \(A\).

**Theorem 2.** For each fixed \(D\) the whole polynomial in (2)
from that set is computable in polynomial space and
\(2^{b(D)}{\rm poly}(m)\) time. Here \(b(D)\) counts nonempty
odd-length paths of edges from \(D\) with all vertices live,
in the graph consisting of the live vertices and the edges of
\(D\) between them. Do not count a path if an endpoint is
incident to any further \(D\)-edge to an inactive vertex.
In particular
\[
               b(D)\le\min(|D|,\lfloor k/2\rfloor)\le m/3 .
 \tag{4}
\]

**Proof.** On edges in \(D\) both outgoing indicators must be
equal. Write this common value on the edge. A dead endpoint
forces zero. At any live vertex between consecutive such edges
the indicators are complements because exactly one incoming
wire is active. Thus the values alternate along each such path,
and pins at the ends force all values or reject. A cycle of
such edges with all vertices live requires even length.
Use one free bit per unpinned path or even cycle. A live vertex
with no incident \(D\)-edge also has its own free bit. These
choices parametrize \(R_D\) bijectively by affine functions,
including loops, which at live vertices would require an
indicator equal to its complement.

On a path of length \(2j\) or an even cycle of that length,
the product of the weights is \((4-z^2)^j\), independent of
the free bit. On a path of length \(2j+1\) there is just one
additional factor \(2+z\) or \(2-z\). Fix only the \(b(D)\)
odd path bits, use the resulting scalar and sum all other
bits by quadratic elimination. The odd paths use disjoint
pairs of endpoints and at least one edge each, proving (4).
All arithmetic has polynomial bit size after scaling by \(2^m\).
\(\square\)

In particular, if every alternating cycle has length two
(two parallel edges in this graph), a lone selected edge of
the parallel pair can give an odd path. A whole selected
cycle never gives an odd path. The distinction is essential.

## 3. The new boundary variables

Write the phase after the path substitutions as
\(q(y,u)\), with \(y\) the \(b(D)\) distinguished variables.
Eliminate the \(u\)'s first with \(y\) symbolic. Every
hyperbolic pair gives a factor two and a polynomial of degree
at most two in the remaining bits. Once no such pair remains,
the linear coefficient of each remaining \(u\) is affine in
\(y\), so summing that bit gives twice the indicator of an
affine equation. In polynomial time this produces a signed
power of two, a quadratic phase on \(y\), and a binary affine
system. Inconsistent systems contribute exactly zero.

**Corollary 3.** If the resulting affine dimension is \(d\)
and the polar rank on this affine space is \(r\), the fixed
set requires only \(2^d\) evaluations. Alternatively at
\(z=1\) expand the phase as \(2^r\) linear characters by the
two-bit identity of [split pairs, Theorem 2](split-pairs.md)
and write each affine check as half of one plus a signed
character. Each of the \(2^{r+b(D)-d}\) products now sums
separately over all \(y\), since its remaining weights are
unary. Extend the characters from the affine solution space to
the original \(y\)'s by elimination. This gives an alternative
cost \(2^{\min(d,r+b(D)-d)}{\rm poly}(m)\). The same argument
works with \(z\) formal. A large polar rank alone does not help
when the unary weights are unequal.

## 4. A sharp middle instance with arbitrary four-regular interactions

**Theorem 4.** Given any loopless four-regular graph on \(b\)
vertices, there is a legal paired layout on \(m=3b\) pairs and
a fixed set \(D\) of \(b\) inactive inputs for which (4) is
tight. The contribution of that set to (2) is
\[
 (z/2)^{2b}\sum_{y\in\mathbb F_2^b}
      (-1)^{\sum_{ij\in E}y_i y_j}
                   (2+z)^{b-|y|}(2-z)^{|y|}.                  \tag{5}
\]
For a connected graph the layout is connected. All output pairs
split, and the construction retains the two different physical
predecessors of every clause.

**Proof.** Orient an Euler tour on each component so that every
vertex has two predecessors and two successors. At vertex \(i\)
make pairs \(D_i,A_i,B_i\). The inactive pair sends its two
ports to the first input ports of \(A_i,B_i\). Assign its
vertex's two outgoing graph arcs to the live pairs, one per pair,
and its incoming arcs bijectively to the second ports of those
pairs. For a live pair at \(i\) assigned arc \(i\to j\), send
its first output to the assigned second port at \(j\). Send its
second output to its own distinct slot at \(D_i\). This is a
bijection with no edge into its own pair. Each triple of pairs
is internally connected, and the original graph connects triples.

Let \(y_i\) be the common output indicator of \(D_i\). Both live
input bits at vertex \(i\) are then \(1+y_i\). On the live
pair assigned \(i\to j\), the output indicators are \(1+y_j,0\).
Its phase is \(1+y_i+y_i y_j\). The two outgoing arcs together
cancel both the constant and the linear terms. This proves (5).
There are \(b\) disjoint single-edge paths. In particular there
is no elimination of extra bits before introducing the fields.
\(\square\)

There is a precise restriction on replacing these weights by
linear characters. On the full \(b\)-cube the Fourier expansion
of \(\prod_i(2+(-1)^{y_i})\) has coefficient \(2^{b-|S|}\)
on every subset \(S\). Hence any exact expansion by signs of
affine functions before summing the outside phase needs all
\(2^b\) terms. This applies over the rationals and every field
of odd characteristic. It does not restrict an algorithm that
uses the actual outside quadratic function jointly.

The other expansion in Corollary 3 can also be exponentially
large on connected simple graphs. Take a cycle of length \(b\)
and add edges at distance two, with \(b\ge 5\). Its adjacency
kernel over the binary field has dimension at most four because
the equation at \(i\) determines the bit at \(i+2\) from the
previous four. Thus the phase rank is at least \(b-4\).
For this example there is an easy transfer along the cycle.
The statement concerns the two separate character expansions.

## 5. Putting back the other inactive sets

Keep exactly the construction of Theorem 4. At each vertex
contract the three physical transfers together **before**
deciding which inputs are inactive. Order the output ports of
the vertex by \(A,B\) and the graph inputs in the matching
order of the two pairs. With \(a,b\) outgoing bits, \(x,y\)
incoming bits and \(T\) as in [split pairs](split-pairs.md),
the resulting transfer is
\[
 M_{ab,xy}=\sum_{c,d,e,f}
       T_{ac,ex}T_{bd,fy}T_{ef,cd}.
\]
At \(z=1\) the physical and Walsh matrices are respectively
\[
 M=\begin{pmatrix}
 2&5&5&12\\4&4&9&9\\4&9&4&9\\7&7&7&7
 \end{pmatrix},\quad
 B=(W\otimes W)^{-1} M(W\otimes W)=
 \begin{pmatrix}
 26&-5&-5&1\\-1&-5&0&1\\-1&0&-5&1\\0&0&0&1
 \end{pmatrix}.                                              \tag{6}
\]
The sixteen-term sum and the matrix multiplication verify
these entries. The same wire cancellation as for (1) holds
on every graph. On a mixed input (01 or 10) each output is
either zero or exactly the same word with weight \(-5\) in
both cases. A double output requires a double input.

**A failed shortcut at five.** Modulo five each vertex has
two equal incoming bits. Write \(S\) for the vertices receiving
zeros. By the first and last columns of (6),
\[
 Z(1)\equiv\sum_{S:\ \forall i\in S,\ d^+_S(i)>0}
                           (-1)^{|E(S)|}\pmod5 .
\]
Here \(d^+_S\) counts successors in \(S\) with multiplicity.
An all-zero input can emit one bit even if mixed inputs
are excluded. The bidirected triangle has five surviving
sets (empty, three pairs, full), each of positive sign.
Its residue is zero, refuting the guess \(26^b+1\).

## 6. Following the actual circuits through all three pairs

**Theorem 5.** At each vertex of Theorem 4 route the input
of \(A\) to the output of \(B\) and vice versa. This partitions
the directed arcs into circuits. Form a multigraph \(J\) with
one vertex per circuit and one edge for each original vertex,
joining its two circuit visits. A loop forbids selection.
Then for the complete formula on \(6b\) variables
\[
                Z(1)\equiv Z(-1)=\#\mathrm{IS}(J)\pmod 2,        \tag{7}
\]
where the middle equality with the independent set count holds
over the integers. Every simple graph of minimum degree two
is realizable as \(J\), with \(b=|E(J)|\).

**Proof.** Use the integral involution
\(X=\left(\begin{smallmatrix}1&1\\0&-1\end{smallmatrix}\right)\).
Recompute \(M(z)\) with the original weights in all three
copies of \(T\). Direct multiplication gives
\[
 (X\otimes X)M(z)(X\otimes X)=
 \begin{pmatrix}
 U&-4z(z+1)&-4z(z+1)&2z^2(z+1)\\
 -z^2-6z-4&0&R&0\\
 -z^2-6z-4&R&0&0\\
 z^2+4z+2&0&0&0
 \end{pmatrix},\quad
 U=z^2+8z+8,\quad R=z(3z+2).                               \tag{8}
\]
Call a change from one to zero along a visit a loss and the
opposite change a gain. Every loss vertex has a factor \(z+1\).
Gains and losses balance around each circuit. Hence at \(-1\)
every visit is constant. The only allowed vertices are empty
and single passages, all of weight one. This gives (7).
For realization make one original vertex for each edge of \(J\),
and send a circuit through the edges incident to each vertex of
\(J\) in any cyclic order. Label the two outgoing arcs at each
original vertex arbitrarily and attach each incoming arc to the
port opposite its designated successor. Minimum degree ensures
no self-arc. These are exactly the bijections in Theorem 4.
Connected \(J\) gives connected wiring. \(\square\)

In particular an ordinary exact count on a single legal,
all-split instance suffices for parity of independent sets.
The sign evaluation itself uses the entire unequal-pair
polynomial. It is not inferred as an integer from parity.

## 7. Exact sparse tests for arbitrary forbidden pairs

A cut sparsifier for equality does not directly test a forbidden
11. On a dense graph, a single pair of selected vertices could
expose any individual edge. The useful quantity here is the
number of *possible words*, before the forbidden-pair tests.
We give a Las Vegas algorithm first, then remove its randomness
in Section 8. All logarithms in costs are binary.

**Lemma 6 (certified subsampling).** On \(O(b)\) positions
in paths or circuits let \(\mathcal W\) be a domain of at most
\(2^H\) words over a constant alphabet, with \(H\ge1\) integral.
Suppose membership can be checked locally along the paths plus
a constant number of additive counters of polynomial range,
with unique counting of each word. Let \(G\) consist of at most
\(b\) arbitrary tests of two positions with bounded incidence.
Write \(d_e(w)\in\{0,1\}\) for failure, \(K_F=\sum_{e\in F}d_e\).
In polynomial space one can enforce \(K_G=0\) exactly in a
weighted sum over the domain in expected time with exponent
\[
 O\left(\log(2+b)+
 \frac{b^{7/8}+H\log^2(2+b/H)}{\sqrt{\log(2+b)}}\right).       \tag{9}
\]
Weights may be local integers of polynomial bit length. The
same holds with a further expansion specifying at most \(O(H)\)
exceptional pair tests, each charged by a function of both ends,
and local counters and checks on the choices. Use bounded-degree
lists and unique local data, or sum local choices explicitly.

**Proof.** Starting from \(G_0=G\), retain a uniform subset
of size \(\lceil |G_i|/2\rceil\) to form \(G_{i+1}\),
stopping at size at most \(q=H+2+\lceil\log_2(2+b)\rceil\).
We seek
\[
       K_{G_{i+1}}=0\quad\Longrightarrow\quad K_{G_i}<q
                       \quad(w\in\mathcal W).                  \tag{10}
\]
Any prescribed \(q\) failing positions are missed with probability
at most \(2^{-q}\), by sampling without replacement. The chance
of failure of (10) at one step is at most \(1/4\) by a union
bound. With the extra logarithm this is at most \(1/(4(2+b))\).
There are at most
\(b\) steps. The additive logarithm is absorbed by the first
term in the numerator of (9).

Check the proposed hierarchy **from the smallest list up**.
Use an exact product of the tests on the smallest list.
If the product \(P_{i+1}\) for the next smaller list has been
certified, evaluate the integer
\[
 C_i=\sum_{w\in\mathcal W}P_{i+1}(w)
                  \binom{K_{G_i\setminus G_{i+1}}(w)}q.        \tag{11}
\]
The binomial is a sum over exactly \(q\) distinct failing tests.
Positivity after summing the certified product proves \(C_i=0\)
if and only if (10) holds. On a nonzero value discard the entire
hierarchy and restart. On zero, set
\[
 P_i=P_{i+1}
    \sum_{\substack{F\subseteq G_i\setminus G_{i+1}\\|F|<q}}
                       (-1)^{|F|}\prod_{e\in F}d_e .
\]
Where \(P_{i+1}=1\), the sum is the full inclusion-exclusion
on failures. Elsewhere the product vanishes. This proves the
induction even on a proposed hierarchy that later fails.
The expected number of trials is at most \(4/3\). The weights
of the desired sum are used only after certification.

For the cost, split paths and circuits into \(O(b^{1/4})\)
bins of size \(O(b^{3/4})\), packing short components whole.
At each level use a fixed owner of each pair, send selected
subsets by their ranks within bin-pair lists at guessed counts,
and check the two endpoint symbols with constant communication
per selected pair. Guessing counts and counters takes
\(O(\sqrt b\log^2(2+b))\) bits overall. By concatenation of
the sublists at level \(i\) the shared length is at most
\(O(\sqrt b+q\log(2+|G_i|/q))\). The final exact list uses
\(O(q)\) bits. Geometric shrinkage gives total length
\(O(b^{7/8}+H\log^2(2+b/H))\), including the optional list.
The disjoint levels have bounded total incidence per position.
Bin time exponents and degrees are \(O(b^{3/4}\log(2+b))\).
Use the signed digit and Boolean contraction procedure of
[split pairs, Theorem 3](split-pairs.md), with scale the last
total length bound, padding to at least \(b^{7/8}\).
The local costs fit its nine-tenths power for large \(b\).
The signed integers have polynomial bit length by summing
absolute values before cancellation. This gives (9), including
every check in (11). For \(H\ge b\) direct tests suffice.
\(\square\)


**Theorem 7.** For every wiring of Theorem 4, let \(c\) count
the routed circuits of Theorem 5. Compute the first \(p\)
integer coefficients of \(Z(y-1)\) and hence \(Z(1)\bmod 2^p\),
\(1\le p\le 6b+1\), in (9) with
\[
 H=c+O\big(p\log(2+b/p)\big).
\]
In particular for \(L=\log_2 b\), the expected time exponent
is \(O(b/L^{3/5})\) whenever
\[
 c=O\left(\frac{b}{L^{1/10}(\log L)^2}\right),\qquad
 p=O\left(\frac{b}{L^{1/10}(\log L)^3}\right).                 \tag{12}
\]

**Proof.** On \(2b\) circuit visits keep all words having at
most \(4(p-1)\) changes. A discarded nonzero word has more
than \(2(p-1)\) losses, hence at least \(p\) loss vertices.
Equation (8) kills it through degree \(p-1\) in \(y\).
Choose one initial bit per circuit and a subset of at most
\(4(p-1)\) visits. Thus one can take
\[
 H=\max\left(1,c+
 \left\lceil\log_2\sum_{j=0}^{\min(2b,4(p-1))}
                                      \binom{2b}j\right\rceil\right).
\]
The local symbol of a visit gives its entering and leaving
bits, checked for consistency along the circuit. Forbid pairs
of visits both of type \(1\to1\). At a vertex with a change
ask for both symbols and use its exact entry of (8). Each
changed visit requests its mate, and only the first in a
fixed order among changed visits charges the entry. To avoid
needing a negative reply at every unchanged visit, each request
is delivered to its mate as well, so a site can tell locally
if either visit changed. There are at most \(4(p-1)\) requests.
At other vertices the local contribution is \(U\) for no
passage and \(R\) for one. Give the first visit weight \(U\)
and each passage a multiplier \(R/U\), after enforcing the
forbidden pair. Evaluate at positive integers \(z=1,\ldots,3b+1\)
so \(U\ne0\). Clear denominators by a common factor \(U\) per
visit, including exceptions. Recover the truncated word sum
at each point by exact division. Its degree is at most \(3b\).
Interpolate and keep the required low coefficients at \(y=0\).
Apply Lemma 6 to the words before the requests, using the same
verified hierarchy for all evaluations. This proves (12).
\(\square\)

## 8. Removing the random choice

**Theorem 8.** Lemma 6 and Theorem 7 hold deterministically,
with the same exponents and polynomial space.

**Proof.** Put \(h=H\ge1\). For a list \(G\) of length
\(n>16h\), grow a subset \(A\) of size \(\lceil n/2\rceil\).
At every step choose a remaining edge \(e\) maximizing the
integer
\[
 D_e=\sum_{w:K_A(w)=0}d_e(w)K_G(w)^h
\]
on the original domain, breaking ties by index. Write \(C_t\)
for the sum without \(d_e\) after \(t\) choices. The drop
is the maximum \(D_e\), at least its average over all \(n\)
edges, including already chosen edges of score zero.
Padding by zeros to \(2^h\) entries, the power mean inequality
gives
\[
 C_t-C_{t+1}\ \ge\ \frac{1}{n}\sum_{K_A=0}K_G^{h+1}
                 \ \ge\ \frac{C_t^{1+1/h}}{2n}.
\]
If the sum vanishes, all surviving words already have no
failures. Otherwise convexity of \(x^{-1/h}\) gives
\[
       C_{t+1}^{-1/h}-C_t^{-1/h}\ge 1/(2nh).
\]
Thus after the half-list is chosen, every survivor satisfies
\(K_G\le C_t^{1/h}\le4h\). Use the exact product for \(A\)
times inclusion-exclusion through degree \(4h\) on its complement.
This is exact even when there are repeated tests.

To compute the scores without an oracle, **recursively compile
the current prefix** \(A\), whose size is at most \(\lceil n/2\rceil\).
Use a direct product for lists of length at most \(16h\).
The resulting prefix product is already exact on every word
by induction. Evaluate each score against it with a single
forced test and the expansion
\[
 K_G^h=\sum_{j=1}^{\min(h,n)} j!\,{h\brace j}
                      \sum_{|F|=j}\prod_{e\in F}d_e ,
\]
where the coefficients count onto maps from \(h\) labelled
positions to \(j\) labels. This is one more subset list, not
an ordered list of \(h\) indices. A score computation contains
only one compiled hierarchy. Recursive calls return descriptions
of lists, so the scoring factors of callers never accumulate
inside nested contractions. The final chosen half is compiled
once more to return the new description.

There are polynomially many calls per node, depth \(O(\log b)\),
and at most \(2^{O(\log^2(2+b))}\) total calls. This multiplicative
overhead fits (9). The extra list, forced test and polynomial
integer bit lengths also fit. Depth-first evaluation uses
polynomial space. This proves the claim. \(\square\)

## 9. Recovering the entire independent set count from ordinary counts

**Theorem 9.** For a simple graph \(J\) of minimum degree two
with \(b\) edges, its integer independent set count is recoverable
from \(\binom{b+3}{3}\) ordinary, unweighted paired SAT counts
on \(O(b^4)\) variables each, by deterministic polynomial-time
postprocessing. All pairs split. Connectivity is preserved for
connected inputs. There is also a block version below.

**Proof.** Use the construction of Theorem 5 at \(z=1\).
Write \(F(D)\) for the physical matrix formed by replacing
the central \(T_{ef,cd}\) in Section 5 by \(D_{ef,cd}\).
In particular \(F(T)=M\). For integer \(j\ge0\) install
\[
                        F(TM^j).
\]
This means \(j\) triples in series feeding a single pair \(T\)
in the central position. The external outputs of each inner
triple are on distinct pairs, and so are its external inputs.
The single pair sends to the two distinct outer pairs. The two
outer pairs send one port outside and one to the central network.
Thus all pairs split, including at interfaces, with no self-return,
and the gadget uses \(6(j+1)\) variables.

Put \(G_j=(X\otimes X)F(TM^j)(X\otimes X)\). For \(0\le j\le3\)
its form is
\[
 \begin{pmatrix} a&l&l&d\\ g&0&r&0\\ g&r&0&0\\ f&0&0&0\end{pmatrix},
\quad
 \begin{pmatrix}
 17&471&12277&323703\\
 -8&-224&-5822&-153590\\
 4&106&2800&73654\\
 5&147&3799&100341\\
 -11&-310&-8049&-212368\\
 7&205&5291&139757
 \end{pmatrix}.
\]
The columns of the second matrix give \((a,l,d,r,g,f)\).
For \(\alpha=(-1860,1189,247,-11)\) the combined column is
\((85,0,0,85,-185,275)\). Consequently substituting
\(P(M)=\sum_{j=0}^3\alpha_jM^j\) for each \(M^j\) kills all
losses. Conservation kills gains. Each empty or passing vertex
has weight 85. The scalar is exactly \(85^b\#\mathrm{IS}(J)\).

For batching, the characteristic polynomial of \(M\) is
\((x-1)(x+5)(x^2-21x-140)\), with four distinct nonzero roots
\(\lambda=(1,-5,(21+\sqrt{1001})/2,(21-\sqrt{1001})/2)\).
Install the **same** exponent \(j\) on a group of \(s\) vertices.
For all fixed outside tensors the scalar is of the form
\[
 \sum_{|k|=s} c_k(\lambda^k)^j,\qquad
 \lambda^k=\prod_{i=1}^4\lambda_i^{k_i}.
\]
Indeed expand the powers by spectral projectors and use
multilinearity. The desired value on this group replaces
\((\lambda^k)^j\) by \(\prod_i P(\lambda_i)^{k_i}\).
All nodes are distinct. In a ratio equal to one, take the
absolute quadratic norm. The factor seven in 140 forces the
last two exponent differences to sum to zero, then 25 forces
the second difference to vanish. The last two roots have
different absolute values, so their differences vanish
individually. Fixed total degree determines the first.
Thus interpolate the polynomial of degree below
\(d_s=\binom{s+3}3\) taking these desired values at the nodes.
Its coefficients \(w_j\) give the exact substitution as
\(\sum_{j<d_s}w_j Z_j\) using ordinary counts. Conjugation
permutes the data, so \(w_j\) are rational. Bit lengths are
polynomial by the product formula for interpolation in this
fixed quadratic field, using conjugates for division.
Take \(s=b\) and divide the answer by \(85^b\).
\(\square\)

With groups of at most \(s\) vertices, enumerate at most
\(d_s^{\lceil b/s\rceil}\) queries on at most \(6bd_s\)
variables, multiplying the interpolation weights. This makes
the cost of the reduction explicit. For example an ordinary
counting exponent \(O(n/(\log n)^{3/5})\) would give by this
method an exponent \(O(b\log\log b/(\log b)^{3/20})\) for the
graph problem, taking \(s=\lceil(\log b)^{3/20}\rceil\).
This conversion loses the target exponent. The theorem shows
what information survives in ordinary counts, with no general
time lower bound inferred from the reduction.

## 10. A wider band at every active size of the earlier loop network

**Corollary 10.** Use the two original six-variable SAT blocks
of [loop precision, Section 6](loop-precision.md), with \(n\)
blocks on each shore, arbitrary permutations and \(c\) alternating
cycles. For \(1\le h\le n\), compute **all** \(D_k\bmod 2^h\),
\(0\le k\le 2n\), deterministically in polynomial space within
(9) with \(b=n\) and
\[
                   H=c+O(h\log(2+n/h)).
\]
This gives the \(3/5\) exponent under (12) with \(b,p\) replaced
by \(n,h\), without a graph class restriction on the cycle
intersection graph. For instance with one circuit the earlier
interval estimate at this exponent allowed \(h=O(n/(\log n)^{7/10})\).
The new guaranteed band is asymptotically wider by a factor
of order \((\log n)^{3/5}/(\log\log n)^3\).

**Proof.** At fixed active size \(k\), keep words with at most
\(2h-2\) changes on the \(2n\) alternating visits. At each
left visit introduce a flag, with fewer than \(h\) flags set.
This costs at most
\[
 2^c\left(\sum_{j\le 2h-2}\binom{2n}j\right)
       \left(\sum_{j<h}\binom nj\right)
\]
possible words including flags. A test on each actual colour-2
edge requires its flag to equal the indicator that both visits
have mask 3. There is exactly one passing flag list whenever
the number of double pairs is below \(h\). All omitted terms
vanish after normalization by [the binary excess formula](loop-precision.md)
\(e=\#\mathrm{changes}/2+\#\mathrm{double\ pairs}\).

For a change request the opposite mask, using both masks to
charge the exact \(L\) entry once. A flagged edge also requests
its partner and charges \(L_{33}\) once. The remaining allowed
edges have mask pairs 00, 03 or 30, so local factors
\(1,L_{03},L_{30}\) suffice, charging a nontrivial factor only
at the nonempty end. All requests together have size \(O(h)\).
Use integer representatives modulo \(2^{2n+h}\), recover the
integer sums, reduce, then divide by \(2^k\) before reducing
to \(h\) bits. These operations preserve the aggregate
divisibility even for signed intermediate filters. Theorem 8
applies with the active count checked locally by subtotals.
Repeat for the polynomially many \(k\). \(\square\)

For independent uniform permutations, the alternating circuit
count has the law of the number of cycles of a uniform permutation.
Inserting the next symbol in one of the existing gaps or as its
own cycle shows \(\mathbb E 2^c=n+1\). Thus
\(\Pr(c>C)\le(n+1)2^{-C}\). The algorithm itself reads the actual
cycles and makes no randomness assumption about them.

## 11. Consequence for the general mode interface

Here is a sufficient condition in terms of the local nonzero
supports **after** any exact summation or change of basis. Use
one profile of [joint contraction](joint-contraction.md),
at scale \(N\) with \(O(N)\) shared bits, \(r=N^{o(1)}\)
growing faster than any fixed power of \(\log N\), maximum
incident length \(O(N/\sqrt r)\), and local evaluation exponent
\(O(N/\sqrt r)\). Make two private copies of each shared bit.
At group \(i\), let \(s_i\) count nonzero local words and put
\(H=\max(1,\lceil\sum_i\log_2 s_i\rceil)\), returning zero for
an empty group support. Then the scalar of the profile can be
computed in polynomial space with exponent
\[
 O\left(\frac{N/r^{1/4}+H\log^2(2+N/H)}{\sqrt{\log r}}\right).
                                                               \tag{13}
\]
This includes \(O(N/(\log r)^{3/5})\) when
\(H=O(N/((\log r)^{1/10}(\log\log r)^2))\).

Indeed enumerate the \(s_i\) locally. On the Cartesian product
of their supports, impose equality on every pair of copies by
Theorem 8. Its proof used the path geometry only for the local
domain counters. Here each group already has an independent
membership oracle. Rank the selected indices per group pair
at fixed counts for each hierarchy level. Each group sees
\(O(N/\sqrt r+r\log^2 N)\) bits, since the levels are disjoint
and the score uses only one additional subset list. The overhead
for count guesses, hierarchy recursion, and digit and basis
choices is \(O(r^2\log^2 N+\log^2 N)\) in the exponent. For
the signed integer scores use ordinary signed digits. For the
final sum split each group weight into basis and digit choices
as in the joint interface, charging each inclusion-exclusion
sign once. All counters and choices have polynomial bit lengths
in \(N\) with polynomially many digit and basis indices per group.
Apply the second solver there with scale \(S\) a sufficiently
large constant times the numerator in (13), using
\(\lfloor r^{1/4}\rfloor\) in its **degree and packing estimates**
instead of \(r\). Indeed the maximum degree is
\(O(S/r^{1/4})\), below \(O(S/r^{1/8})\), and
\(\log S=\Theta(\log N)\). The original group count for
enumerating digits stays \(r\). All overhead fits (13).

Thus no small-cut or sparsity assumption on the *locations*
of the surviving tests is required. This criterion measures
support before enforcing shared bits. Full local supports on
\(\Theta(N)\) shared bits give \(H=\Theta(N)\), leaving the
square-root denominator. Sparse global solutions alone do not
yield the stated improvement.

## 12. Applying the test to signed sums instead of local supports

There is a second use of (13) where the local tables may be
completely dense. Denote the two endpoint bits of each wire by
\(x_e^+,x_e^-\). In the actual coefficient ring put
\[
 A(d)=\sum_{x:\, x^+\oplus x^-=d}\prod_i f_i(x_i).
\]
Here \(x_i\) is the whole local word. The desired answer is
\(A(0)\). Counter choices and invalid local codes are incorporated
in \(f_i\) before defining these sums. In particular, a zero
caused by cancellation counts as zero even if its summands
occupy every local word.

**Proposition 11.** Suppose at most \(2^h\) distinct nonzero
discrepancies have \(A(d)\ne0\). For an integer \(a\ge1\)
with \(a=O(N)\), (13) holds with \(H=h+a+\lceil\log_2(2+N)\rceil\)
and probability of error at most \(2^{-a}\) per profile.
The same assertion holds if there are arbitrarily many such
discrepancies of weight at most \(4H\), on doubling the per-level
degree cutoff to at least \(4H\). Use a sufficiently large
absolute additive constant in \(H\) for \(B=O(N)\).

**Proof.** Use the random hierarchy once with threshold \(4H+1\)
and the smallest list checked directly. A given discrepancy
of weight at most \(4H\) is handled exactly on every level.
For a fixed larger word, conditional on the list at any step,
the chance of missing all failures when at least \(4H+1\)
remain is at most \(2^{-4H-1}\). Union bound over steps and
over the specified heavy words. The resulting polynomial
filter \(P\) depends on \(x\) only through \(d\). Thus the
computed sum is exactly \(\sum_d A(d)P(d)\). This is why
the same sampled lists must be used across all digit, sign
and basis choices. The proof works also with zero divisors
and finite precision. For many profiles add the log of their
number to \(a\) for a simultaneous guarantee. \(\square\)

This is a promised Monte Carlo result. The positivity check
(11) is invalid on a signed measure. An exact alternative
under the additional promise that heavy surviving words are
contained in a known locally checkable domain of size \(2^h\)
is to compile Theorem 8 on that domain with nonnegative unit
weights, then apply its lists to the signed contraction. Keep
the \(4h\) cutoff for all other light words. The certificate
for that domain alone does not verify the containment promise.

**A fully dense example.** Take an even number \(2t\) of wires
between each adjacent pair of groups. Write the two halves
of its local word as \(u,v\). Use local signs
\((-1)^{u\cdot v}\) on the first end, and
\((-1)^{u\cdot v+\ell(u,v)}\) on the other, with a linear
form \(\ell\). The inner product with shift \(d=(s,t')\)
vanishes unless the coefficients of \(\ell\) are \((t',s)\),
by summing the resulting linear sign. Each group can multiply
its local sign by an arbitrary integer function of a total
of \(j_i\) linear measurements of all its incident bits,
mixing different neighbours. In the rational Walsh expansion
of these functions there are at most \(2^{\sum_i j_i}\)
products of linear signs. Each forces one discrepancy string
by the preceding identity. The possible strings lie in a
known affine image of that many choices, including the
base shift. The support bound descends to every reduction
of the integer sums, without dividing by two in the residue
ring. Taking all multipliers odd and nonzero leaves every
local word present. The example also permits direct algorithms
using its known linear structure. It illustrates the difference
between the two criteria, not a sparsity result for general
Cauchy tables.

## 13. A full discrepancy cube for the actual eight-slot row kernel

**Proposition 12.** Use the eight-slot test in
[joint contraction](joint-contraction.md), \(L=8,t=1,T=17\),
and refine the profile by fixing cheap weight two in each
direction of each packet. Both exponent lists are
\((2,0,0,0),(0,1,0,0)\) in that order. Retain the original
two signed binary clauses and the two row equalities of that
test. Allow the columns of each parity across packets to be
paired by arbitrary Eq2 connections. For \(n\) packets, every
one of the \(4^n\) discrepancies has \(A(d)>0\) over the
rationals. There is also a connected ring of packets on
which all \(4^n\) survive modulo \(2^{313n}\), and at least
\(3^n\) survive already modulo \(2^{16n+1}\).

**Proof.** Write \(\mathcal C(T)=\prod_{j=-8}^7(T-j)\).
The physical row entry at column \(y\) is
\(\mathcal C(17)/(\mathcal C'(0)(17-y+x))\). It is strictly
negative, since the derivative has seven negative factors.
For a row crossing to its own parity of columns, the first
forward difference is strictly negative too, because the
positive denominator decreases with the column. With a fixed
local column word, each row has a nonpositive constant and
strictly negative coefficients on the first two Newton modes.
The two signed clause forms are \(1-c+ac\) and \(1-b+bd\)
and each equality is \(1-e-g+2eg\) in its own row arguments.
Thus every constant is positive after composing these forms,
first-mode linear terms are positive, and the square of mode
zero has positive coefficient. The product on each shore
inherits these properties. Outgoing factors are the square
of the sum of the bits or the sum with multipliers \(0,1,2,3\).
All are nonnegative, strictly positive on the all-one input.
All-one respects every Eq2 pairing simultaneously. This proves
strict positivity for every discrepancy, even after any common
relabeling of the codes. This sign argument uses the actual
test at \(T=17\), with signs as specified.

For the ring use the four odd columns \((u,a,v,a)\) in order
and the even columns \((b,c,b,c)\). Sum \(a,b,c\) privately,
identifying \(v\) with \(u\) of the next packet around the
ring. Thus all copies of a column variable have multiplicity
two. Each packet is internally connected at the level of the
deformed transfer and successive packets share an actual bit.
The row-clause positions and the two halves of each Eq2 have
their original parity groups. Here connected refers to the
packet coupling, without claiming connectivity after undoing
the deformation.

Let \(x_{uv},y\) be the four-entry tables for even and odd
rows, ordered by the even and odd row codes respectively as
first and second bits of the common index. In \(x\) the first
bit selects the coefficient and the second the outgoing
factor. In \(y\) the roles reverse. Set
\[
    R_j(u,v)=\sum_{i=0}^3 x_{uv}(i)y(i\mathbin{\mathrm{xor}}j).
\]
The answer at discrepancy string \(d\) is
\(\operatorname{tr}\prod_i R_{d_i}\). Direct rational arithmetic
gives positive integers \(7^7R_j(u,v)<2^{312}\) and the following
entry valuations in order \(j=0,1,2,3\):
\[
 \begin{pmatrix}17&16\\15&14\end{pmatrix},
 \begin{pmatrix}17&15\\14&15\end{pmatrix},
 \begin{pmatrix}18&17\\16&15\end{pmatrix},
 \begin{pmatrix}18&20\\15&16\end{pmatrix}.                    \tag{14}
\]
For reproduction, replace each row by its local constant plus
its crossing column-zero value times \(s\) and first difference
times \(t'\). In the resulting degree-four polynomial take
\([s^2]\) and \([t']\) by ordinary multiplication or centered
differences. The sixteen integer numerators are in the record.
Clearing the odd denominator on all \(n\) packets gives a
positive sum of \(2^n\) terms, each below \(2^{312n}\).
For the smaller precision restrict the alphabet to \(0,2,3\).
Relative to the 11 valuation, a 00 step costs at least two,
a 01 step costs at least two, and a 10 step costs at least
minus one. In a closed word 01 and 10 have equal counts.
The unique minimum is the all-one path, of cost at most \(16n\).
This proves both assertions. \(\square\)

There is a precise obstruction to a low-degree selector here.
Any multilinear polynomial which is one on zero and zero on
the other surviving discrepancies must restrict on the
\(\{0,2\}^n\) subcube to \(\prod_i(1-x_i)\), by Boolean
inversion even over the residue ring. Hence its degree is at
least \(n\) at the smaller precision and \(2n\) at the larger.
For a selector required to annihilate the weighted entries
only modulo the precision, reduce the selector modulo two
first: every nonzero surviving weight forces an even multiplier.
The same degree bound holds when the zero entry must be
preserved, forcing an odd multiplier there. A selector that
only gets the **sum** right need not distinguish these words.
The ring itself has a two-state transfer algorithm; it defeats
a support argument, not joint contraction. This is a fixed-size
packet kernel and a refined profile. It does not impose the
growing packet schedule or sum over the other weight profiles.

## 14. A growing-packet version at the rational evaluation point

**Proposition 13.** Let \(L=2^a\ge4\), \(m=L/2\), and use
full packets with \(T=1+2L\) splitting on the low bit. Pair
rows within each parity of a packet into binary equalities
and clauses of the form \(x\lor\neg y\) (either order).
Pair the columns by arbitrary Eq2 links respecting groups.
Use the Newton basis and fix **any** weight \(w\le m\) of
the two crossing directions combined per packet, or combine
all packets on the same unordered group pair at total weight
\(w\le m\). With the shortest binary encoding on each list,
every discrepancy has strictly positive rational weight.

**Proof.** The derivative at zero is negative for even \(L\).
Apart from that common negative prefactor, the \(j\)-th entry
on a crossing tile is \(1/(D-2j)\) with \(D>2(m-1)\).
Its \(k\)-th difference at zero is
\[
             \frac{2^k k!}{\prod_{j=0}^k(D-2j)}>0
             \qquad(0\le k<m)
\]
by induction. After negating every row, constants are
nonnegative and all mode coefficients strictly positive.
In these negated variables a clause is \(1+y+xy\) up to
orientation and an equality is \(1+x+y+2xy\).
At the all-one column assignment every constant of a negated
row is positive. Thus a paired factor has positive coefficient
at all monomials of degrees zero, one and two in its incoming
modes. The product on that parity covers every monomial of
total degree at most \(m\), hence every permitted list.
Each outgoing moment is positive there as well. On every
other assignment the contributions are nonnegative.

For \(s\) lists the valid set occupies more than half the
\(2^{\lceil\log_2 s\rceil}\) codes, including at \(s=1\).
It intersects every XOR translate of itself. Choose such an
intersection independently on each group pair. All incoming
degrees obey the bound and the same all-one assignment works
throughout. This proves the assertion under any common
permutation of the codes. \(\square\)

For example take \(w=m\) per packet. Even just in one direction
there are at least \(2^{\lfloor\sqrt m\rfloor-1}\) lists:
choose a subset of weights \(2,\ldots,\lfloor\sqrt m\rfloor\)
and fill the deficit with ones. These particular weights
give a growing cube. They need not exhaust the mode budget.

One explicit finite precision follows from height. First each
entry has odd reduced denominator: for a removed
factor \(T-j\), the consecutive product of \(2L\) factors
contains at least \(\lfloor 2L/2^s\rfloor\) multiples of
\(2^s\) before removal. For \(1\le s\le a\), after removal
this is at least the sum of the two factorial counts, and
the factorials have no higher terms. For a sharper bound use
\[
 \left|\mathcal C(T)/\mathcal C'(0)\right|
          =L\binom{3L+1}{2L}\binom{2L}{L}.
\]
Hence all denominators divide the odd part of
\(\mathrm{lcm}(1,\ldots,4L)\), at most \(2^{8L}\).
Indeed for a power of two \(2k\) the ratio of consecutive
dyadic lcms divides \(\binom{2k}k\), by the factorial valuation
formula for each new prime power. Multiply the bounds \(2^{2k}\)
over the dyadic steps. With this common odd denominator
a cleared entry is below \(2^{15L}\). For \(n\) packets
each cleared row, in
absolute coefficient sum with the constant included, is
at most \(2L\,2^m 2^{15L}\). A paired factor after clearing
two rows is bounded by five times the square of this bound.
Each outgoing moment is at most \(2^m\) and their total
multiplicity at either endpoint, summed over packets, is at
most \(nm\) per shore. There are at most \(2^{nL}\) column
assignments and \(2^{3nL}\) code choices (weak compositions
of total degree at most \(L\) among \(L\) modes per packet,
with rounding). Hence all discrepancies survive at precision
\(32nL^2\), a loose bound obtained by comparing
positive integer numerators to that power of two. This exceeds
the precision scale \(O(nL^2/u)\) of the targeted recursion.
The proof concerns full local packets with the stated grouping
and profile. It supplies neither a full recursive label
construction nor a dense-profile obstruction at that lower
precision.

## 15. Finite checks

Run `python -B experiments/pair_gauss.py` with NetworkX installed.
The [record](../results/pair_gauss.json) contains 101 regressions
against the marked layers in [split pairs](split-pairs.md) and
84 labelled permutations on two or three pairs, including
pair-preserving returns. For all 185 the full polynomial obtained
by path substitution and quadratic elimination matches clause
enumeration. There are 406 zero quadratic sums, with repetitions.
Eight routed examples compare both local bases, (7), the
mod-five test and the low-word truncation. Two also use direct
clause enumeration. Three examples test the full rational
interpolation against ordinary block counts, using 10, 20
and 35 exponents.

The certificate example uses 36,674 labelled words with at most
two changes in a 192-visit circuit. A deliberately bad split gives
a nonzero certificate. A second hierarchy gives 18,433 surviving
words, checked directly. The deterministic score test uses 338
labelled failure patterns on 257 tests, with one surviving word.
All 617 permutation pairs through \(n=4\) in Corollary 10
give 16,351 individual layer/precision comparisons against
direct summation over the original five allowed masks.
The fully dense sign example leaves 4 of 1,024 shifts. For
12 eight-slot evaluations the sum of the zero-shift entries
agrees with the physical row calculation. At \(t=5,z=-1\)
in the deformation notation, precision 48, weights 6 and 9,
447 of 512 shifts survive. The ring tests compare the physical
coefficient extraction to modular Newton multiplication and
check 9,840 strings of the smaller alphabet through length eight.
At \(L=4,8,16,32,64\) the tests verify every crossing forward
difference and count the lists at weight \(L/2\).
These checks enumerate small domains or multiply matrices.
They do not implement the asymptotic Boolean contraction routine
or constitute Lean proofs. The open task for the full time target
is to compress the case of linear entropy and linear precision
without enumerating all candidate words.
