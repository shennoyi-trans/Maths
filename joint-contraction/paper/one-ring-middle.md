# A complete cubic count inside the middle of one shared-source cycle

Use the integer expansion in [Overlapping cycles, Theorem 6](overlap-blocks.md).
At a site \(i\) write \(j,k\) for its two targets. The allowed physical
formulas have two private clauses forbidding \(000,101\) on
\((A_i,B_i,Y_i)\), and one clause forbidding \(B_i=1\) and two
prescribed port bits. Every \(A_i,Y_i\) is targeted exactly once.
Equal incoming prescriptions give \(\epsilon_i=+1\), unequal ones
give \(-1\). No dummy weights are required. The expansion polynomial is
\[
 F(z,w)=\sum_{U\cap N(U)=\varnothing}
      (-2z)^{|U|}(-1)^{|N(U)|}(5w)^{q-|U|-|N(U)|}
      \prod_{i\in U}\epsilon_i,
\]
where \(q\) is the number of sites and \(N(U)\) is the set of
sources with a target in \(U\). The physical evaluation is \(F(1,1)\).
For a word \(x=\mathbf1_U\) call a row empty if \(x_i=x_j=x_k=0\).
The exponent of \(w\) is the number of empty rows. A contributing
word with no empty row is exactly a solution of
\(x_i=\operatorname{NOR}(x_j,x_k)\) at every site, with NOR equal
to one precisely on input \(00\).

Draw one undirected edge between the two targets of each source.
This graph on the sites is 2-regular. Orienting each component and
calling its tails and heads \(P(i),Q(i)\) gives two permutations.
The oriented cycles are the cycles of \(Q P^{-1}\). This graph
differs from the directed graph of the actual reads.

## 1. A construction preserving the two permutations

**Theorem 1.** For every cubic ternary SAT formula \(\Phi\) with
\(n\) variables, \(n\) clauses, three distinct variables per clause
and arbitrary signs, construct in linear time a routing of
\(q=102n\) sites with a **single** shared-source cycle. Both
permutations are fixed-point-free, with \(P(i)\ne Q(i)\) everywhere.
All signs can be positive except for \(n\) prescribed sites. Then
\[
 [z^{42n}]F(z,1)=F(1,0)=[z^{42n}w^0]F(z,w)=2^{42n}\#\Phi .       \tag{1}
\]
In fact every maximum-size admissible set has size \(42n\)
and satisfies the NOR equations, and conversely. The physical
incidence graph is connected even if the input has many components.
The layer has density \(7/17\), with \(q-2|U|=3q/17\), outside
both asymptotic bands of Overlapping cycles, Theorem 7.

### A ten-site connector

A source needing a second target will read the bit at local site
0. The connector itself reads one external target \(t\). Give its
rows \(0,\ldots,9\) these ordered pairs of targets:
\[
 (2,3),(7,8),(6,7),(5,6),(t,1),
 (3,4),(9,0),(8,9),(1,2),(4,5).
\]
Its target graph is exactly the path \(t,1,2,\ldots,9,0\).
The external read of 0 closes its remaining degree. Every row
has two distinct targets different from itself.

The unique largest admissible set on the ten sites is
\(D=\{1,2,3,9\}\), even if we remove both external constraints.
It is also the unique NOR solution for both values of \(t\).
Here is a short exhaustive certificate using masks with bit zero
least significant. For the independent-set test take \(t=0\)
and ignore the incoming read of 0. Run the NOR test for both
values. The following loops use only bit and integer operations.

    E = [(2,3),(7,8),(6,7),(5,6),(10,1),
         (3,4),(9,0),(8,9),(1,2),(4,5)]
    for t in (0,1):
        for x in range(1024):
            y = x + 1024*t
            hit = sum((((y >> a) | (y >> b)) & 1) << i
                      for i,(a,b) in enumerate(E))
            if (x & hit) == 0 and x.bit_count() >= 4:
                assert x == 526
            assert (x == (1023 ^ hit)) == (x == 526)

Mask 526 has four bits and is admissible. Its bit 0 is zero
and its bit 1 is one, so neither external bit can change feasibility.
All ten signs are positive.

### Variable and clause cycles

For each variable and each clause make six sites numbered cyclically
from 0 to 5. Give every site its successor as first target. In a
largest alternating set the even sites of a variable represent true
and its odd sites false. Reserve a different site of the appropriate
parity for each literal occurrence, one selected exactly when the
literal is true. There are three slots per parity.

At a clause, each even site takes as second target the reserved
site of one literal. Only these \(3n\) extra reads have been used.
Give each clause site 0 a negative sign, and give all other original
sites positive signs. These signs are realized by the two incoming
port prescriptions and are independent across sites.

The internal successor arcs use one incoming and one outgoing
slot at every site. In the target graph the partially completed
rows join distinct odd clause sites to distinct variable sites.
They form a matching of size \(3n\). Include all isolates, so
there are \(9n\) path components. At one end of each path a
successor target still has its source's second slot free, and
at the other end a target still has its extra incoming slot free.
An isolate has both slots. Order the paths cyclically, insert one
ten-site connector per gap and use the free source at the first
end to read its 0. Take the free target of the next path as \(t\).
The connector paths concatenate these components into one cycle,
retaining all degrees. This also proves physical connectivity
since a target edge gives a path through its source in the formula.
There are \(12n+90n=102n\) sites.

### Why all completions count correctly

Independent sets use at most three sites per six-cycle and four
per connector. For any truth assignment choose the corresponding
variable phases, all odd clause phases and \(D\) in every connector.
This attains \(6n+36n=42n\). Every maximum set must saturate
each bound. Thus all six-cycles alternate, and the even phase
of a clause is allowed precisely if all three literals are false.
Every unselected cycle site then sees a selected successor, and
all connectors obey NOR. Conversely in a NOR word all connectors
are fixed, so variables alternate. In a clause each odd bit
is the complement of the next even bit. Each even bit is the
next even bit times the indicator that its literal is false.
Hence either every even bit vanishes, or all literals are false
and the even phase is possible as well. This proves both directions.

With no empty row, \(|N(U)|=q-|U|\). The weight at \(z=w=1\)
is consequently \(2^{42n}\) times the sign product since \(q\)
is even. Every false clause gives two choices of opposite sign,
and every true clause gives one choice of positive sign. Summing
over phases yields (1). \(\square\)

For each fixed exponent \(\alpha>0\), a uniform time bound
\(2^{O(q/(\log q)^\alpha)}\) for this coefficient would imply
the same exponent for complete cubic counting, since \(q=102n\).
This is a reduction to a **coefficient**. The physical count
\(F(1,1)\) is odd and in general contains all smaller terms.
Consequently (1) cannot be substituted for that evaluation.

## 2. Extracting the layer from ordinary counts at small overhead

**Theorem 2.** A deterministic reduction from cubic counting to
ordinary full counts on the single-cycle routings above uses, for
any block size \(2\le b\le n\),
\[
       2^{O(n\log b/b)}\quad\text{queries of size }O(n\log b).
\]
The reduction uses polynomial space and polynomial time per query
apart from the oracle. In particular a polynomial-space scalar
algorithm on these routings with time exponent \(O(m/(\log m)^\alpha)\),
\(m\) the number of variables, gives general cubic counting with
exponent
\[
               O\left(\frac{n\log\log n}{(\log n)^\alpha}\right).
                                                               \tag{2}
\]
For \(\alpha=3/5\) this would beat the square-root logarithm.
The extra iterated logarithm in (2) is included in the bound.
This gives an equivalence of the **existence** of an improvement
by a fixed power of the logarithm, since the queried formulas
themselves are cubic. It does not supply the oracle.

### Matrices made from three ordinary sites

At the physical evaluation the row factor with local bit \(x\)
and the OR \(h\) of the two read bits is
\[
                 L_\epsilon=\begin{pmatrix}5&-1\\-2\epsilon&0\end{pmatrix}.
\]
On a directed read replace its target \(t\) by a new bit 0 of
a three-site connector whose target pairs are
\((1,2),(2,0),(t,1)\). Thus the target graph replaces the original
endpoint by a path \(0,2,1,t\), preserving the single cycle.
Here the numerals name local sites, not fixed bit values.
With entry bit \(x_0\) held fixed and target bit \(t\) held fixed,
sum over \(x_1,x_2\). For sign triples \(+++,+-+,++-\)
one gets respectively
\[
 A=\begin{pmatrix}121&-27\\10&-2\end{pmatrix},\quad
 B=\begin{pmatrix}125&-23\\10&-2\end{pmatrix},\quad
 C=\begin{pmatrix}125&-27\\10&-2\end{pmatrix}.
\]
Indeed each entry sums the four products
\(L_+(x_0,x_1\lor x_2)L_{\epsilon_1}(x_1,x_2\lor x_0)
L_{\epsilon_2}(x_2,t\lor x_1)\).
Concatenation is matrix multiplication. An empty word is the
identity. A connector only replaces one actual read, leaving
every other read of the original variable in place.

### Short positive words suffice

**Lemma 3.** For every \(d\ge 1\), homogeneous degree \(d\)
polynomials in the four matrix entries over the rationals
are determined by their values on positive words in \(A,B,C\)
of length \(O(\log(2+d))\), including the empty word.
A nonsingular square evaluation table can be found in polynomial
time in \(d\).

**Proof.** We give details of the length bound, since sequential
powers of a single matrix can cost a polynomial factor in size.
Use the fixed-generator expansion theorem of
[Bourgain and Gamburd, Theorem 1](https://annals.math.princeton.edu/wp-content/uploads/annals-v167-n2-p07.pdf).
Write \(U=BA^{-1}, V=CA^{-1}\). Direct multiplication gives
\[
 U=\begin{pmatrix}-5/7&148/7\\0&1\end{pmatrix},\quad
 V=\begin{pmatrix}5/7&27/7\\0&1\end{pmatrix},\quad
 UVU^{-1}V^{-1}=\begin{pmatrix}1&-4/7\\0&1\end{pmatrix}.
\]
Let \(T\) be the 196th power of this commutator. Then
\[
 T=\begin{pmatrix}1&-112\\0&1\end{pmatrix},\qquad
 R=ATA^{-1}=\begin{pmatrix}4841&-58564\\400&-4839\end{pmatrix}.
\]
Both are integral determinant-one parabolics. Their fixed points
are infinity and \(121/10\). The limit set contains these points
by iteration and infinitely many translates of the second by
powers of the first. This verifies the non-elementary hypothesis.
In particular the symmetric generators \(T,R,T^{-1},R^{-1}\)
give a uniform spectral gap at the top on \(\mathrm{SL}_2(\mathbb F_p)\)
for every sufficiently large prime, hence on its projective quotient.

We need **positive** words and make the passage explicitly.
Work projectively modulo such a prime avoiding the determinants.
Let \(G\) be generated by the three matrices and
\(G_0=\mathrm{PSL}_2(\mathbb F_p)\). The group contains \(G_0\)
by the expansion just cited, and the index is at most two by
determinant square class. Let \(D\) average the left regular
unitaries of the ten words consisting of the identity and the
nine ordered products of two letters, with multiplicity.
The operator \(DD^*\) averages their ratios. These ratios include
\(U,V,AUA^{-1},AVA^{-1}\) by comparison with \(AA\).
Consequently \(T,R\) and their inverses are words of bounded
absolute length in the ratios.

On functions of mean zero in each \(G_0\) coset, the spectral
gap bounds the sum of squared displacements by the four symmetric
generators **below** by a constant times the squared norm.
Telescoping a word of length \(l\) in unitary operators bounds
its squared displacement above by \(l\) times the sum of the
squared displacements by its letters. Thus the Dirichlet form of
\(DD^*\), which is half the mean squared displacement by the
ratios, has a uniform positive gap there. This subspace is
invariant under \(D,D^*\). On coset-constant functions orthogonal
to constants there is at most one dimension. If both letter
classes occur, the identity and a mixed product have opposite
classes, so the absolute eigenvalue is bounded away from one.
If all letters are of nonsquare class, replace \(G\) in this
argument by \(G_0\) itself, since all two-letter products lie
there. The all-square case already has \(G=G_0\).

It follows that \(D\) contracts the orthogonal complement of
constants by an absolute factor below one. Starting at the
identity, after \(O(\log p)\) steps the counting-measure
\(\ell^2\) error from uniform is less than \(1/|G|\) in the group
used. Every point has positive mass. Thus positive words of length
\(O(\log p)\) cover at least \(G_0\) projectively. Inverses occur
only in the proof of expansion, never in a physical routing.

Take a prime \(p>2d+1\) of order \(O(d+1)\) for large \(d\)
by Bertrand's postulate. A homogeneous polynomial vanishing
on the words modulo \(p\) vanishes in particular on
\[
                  \begin{pmatrix}1&u\\v&uv+t\end{pmatrix}
\]
for every \(u,v\in\mathbb F_p\) and every nonzero square \(t\).
The substituted polynomial has individual degrees at most \(d\)
in \(u,v,t\). Each evaluation set has size greater than \(d\).
Univariate interpolation in succession gives the zero polynomial.
Substitution of \(t=w-uv\) and homogeneity now give zero on the
entire formal matrix space. Hence the integer evaluation table
has full column rank modulo \(p\) and over the rationals.
For a finite exceptional range of \(d\) use a larger fixed prime.

No spectral constants are needed by the algorithm. Enumerate
positive words by increasing length, stopping at rational rank
\(\binom{d+3}{3}\). The length bound makes the list polynomial,
and each matrix has \(O(\log(2+d))\)-bit entries. Exact elimination
and its output have polynomial bit complexity by minor bounds.
\(\square\)

### Recovering the full coefficient

Choose one incoming read at each original site of Theorem 1.
Partition the chosen reads into blocks of at most \(b\).
For a block of \(d\) reads insert the same formal matrix \(M\)
on all of them. The answer is homogeneous of degree \(d\) in its
entries, even if some of the touched sites also read one another.
Setting \(M=\operatorname{diag}(1,z)\) preserves the actual shared
bit and weights the selected target by \(z\) exactly once.
With this substitution on all blocks the answer is \(F(z,1)\).

Invert the evaluation table of Lemma 3 for each block size, then
apply the diagonal substitution. This expresses the target
polynomial as a sum over tuples of physical word choices, weighted
by products of univariate rational polynomials. Take the coefficient
of \(z^{42n}\), then divide by \(2^{42n}\) using (1).
There are at most \(\binom{b+3}3^{\lceil 102n/b\rceil}\) tuples.
Every query uses \(O(n\log(2+b))\) sites, still with one cycle.
Clear one common determinant per block prior to accumulation.
Total bit lengths stay polynomial since there are \(O(n)\)
blocks and the logarithm of the number of terms is polynomial.
Stream tuples to keep polynomial working space. Choosing
\(b=\lceil(\log n)^\alpha\rceil\) for sufficiently large \(n\)
gives (2). \(\square\)

## 3. Fixed clauses, one fixed ring, only the ordering varies

**Theorem 4.** Theorem 2 holds with all incoming prescriptions
zero and **identical local clauses**. All queries for a given
input and block size can have exactly the same labelled target
cycle. After renumbering its sites cyclically, the only variable
input is a single permutation \(\pi\) assigning the edges of
this cycle to the sources. Write \(\pi(i)\) for the source
assigned to edge \(i,i+1\). Thus the sole required oracle is
the scalar
\[
 Z_\pi=\sum_{x\in\{0,1\}^m}\prod_{i\bmod m}
    \begin{cases}
      5 & x_{\pi(i)}=0,\ x_i=x_{i+1}=0,\\
     -1 & x_{\pi(i)}=0,\ x_i+x_{i+1}>0,\\
     -2 & x_{\pi(i)}=1,\ x_i=x_{i+1}=0,\\
      0 & \text{otherwise}.
    \end{cases}                                               \tag{3}
\]
Every queried instance has \(\pi(i)\notin\{i,i+1\}\).
The parameter \(m\) now counts sites, each using three variables.

**Proof.** Replace the three letters by six-site connectors.
All have the same target path \(t,1,2,3,4,5,0\) and positive
signs. The entries of the following rows list the two targets
of successive sources, in order from 0 to 5.

| letter | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| \(A'\) | \(t,1\) | 2,3 | 3,4 | 4,5 | 5,0 | 1,2 |
| \(B'\) | \(t,1\) | 2,3 | 4,5 | 1,2 | 5,0 | 3,4 |
| \(C'\) | \(t,1\) | 2,3 | 4,5 | 5,0 | 1,2 | 3,4 |

Holding 0 and \(t\) fixed, the sums over the 32 interior words are
\[
 \begin{pmatrix}14379&-3171\\1310&0\end{pmatrix},\quad
 \begin{pmatrix}14363&-3163\\1310&0\end{pmatrix},\quad
 \begin{pmatrix}14339&-3163\\1310&0\end{pmatrix}.
\]
For \(U=B'(A')^{-1},V=C'(A')^{-1}\) their commutator is
upper unitriangular with off-diagonal \(32/692335\).
Powering by \(692335\cdot4154010\) gives \(T\) with off-diagonal
\(132928320\). Its conjugate by \(A'\) is the integral matrix
\[
             R=\begin{pmatrix}
          -602767679&6616180512\\-54915200&602767681
                 \end{pmatrix}.
\]
These two parabolics have distinct fixed points, as before.

For **exact** lengths omit the identity from the averaging operator
in Lemma 3, retaining the nine ordered products. Its ratios still
include \(U,V,A' U(A')^{-1},A' V(A')^{-1}\). In the case of
two letter classes there are both square and nonsquare products,
since a repeated letter gives a square. The rest of the contraction
argument is unchanged. Thus words of one fixed even length
\(O(\log(2+d))\) suffice at degree \(d\). Try successive lengths,
using only the current length's table. Multiplying all words on
the right by a fixed invertible word preserves full rank, since
it makes an invertible linear change of the four matrix entries.
One can therefore pad every table to the largest length found.

Set every original sign positive and partition sites by the
**desired** sign in Theorem 1 before forming blocks. For a block
with desired sign \(\epsilon\), interpolate
\(M=\operatorname{diag}(1,\epsilon z)\).
Since each site is targeted once on the designated reads this
restores its sign exactly once, leaving both exclusion tests
intact. At most one extra partial block is needed. Use the same
fixed length at every designated read. Only the row assignments
of the three variable rows within each six-site connector change.
The path and its labels stay fixed. This proves the assertion.
\(\square\)

### The remaining scalar as a pair of cyclic matrices

A useful direct reformulation of (3) uses
\(D=\left(\begin{smallmatrix}5&-1\\-1&-1\end{smallmatrix}\right)\)
and \(E=\left(\begin{smallmatrix}-2&0\\0&0\end{smallmatrix}\right)\).
The table for \(x_{\pi(i)}=b\) is the matrix \(D\) or \(E\) on
\((x_i,x_{i+1})\). Let \(R_b\) project a two-state index to bit
\(b\). The exact trace formula is
\[
 Z_\pi=\sum_{y\in\{0,1\}^m}
       \operatorname{tr}\prod_{i\bmod m}
             R_{y_i}\big(D+y_{\pi(i)}(E-D)\big).
\]
In the expansion selecting \(E-D\) on \(S\), only the sites in
\(\pi(S)\) keep a projector, always \(R_1\). This uses the same
permutation throughout. Here \(\det D=-6,\ \det(E-D)=-8\).
If successive positions of \(\pi(S)\) are separated by a word
of edge matrices, its scalar is the \(11\) entry of that product.
This gives an explicit middle-order contraction on a cycle with
one return permutation and no arbitrary input tensors. A shortcut
summing all projectors independently of the selected edges would
drop precisely the dependence on \(\pi\).

## 4. Finite checks, scope and related arguments

Run with Python 3.13, assertions enabled, from the research root.

    python -B experiments/one_ring_middle.py
    python -B experiments/uniform_ring.py

* [Construction checker](../experiments/one_ring_middle.py) and
  [record](../results/one_ring_middle.json). Exhaust both inputs
  and all 1,024 words of the connector, all local phase equations,
  then the maximum candidates on six constructed routings. The
  original truth counts are 5, 7, 9, 17, 33, 49. The corresponding
  unsigned candidate counts are 11, 15, 25, 59, 137, 225.
  The record includes the two permutations, the physical ports
  and sign masks. The first draft of the checker paired the wrong
  free ends of the initial paths. The outgoing degree assertion
  caught this. In the implemented order a matched path starts at
  the clause successor and ends at the variable occurrence. This
  leaves the incoming and outgoing slots used in Section 1.
* [Uniform checker](../experiments/uniform_ring.py) and
  [record](../results/uniform_ring.json). Recover the entire signed
  polynomial of a four-site example from 160 ordinary 192-variable
  counts, and of a five-site example from 400 ordinary 267-variable
  counts. For each query independently eliminate the raw unsigned
  three-variable clauses and compare with the signed transfer
  computation. Verify the same labelled ring in every query of
  each example and the identities \(625-20z\) and
  \(3125-150z-4z^2\) by exact rational interpolation.
  The raw elimination used at most seven remaining neighbours on
  these tests. This small number is specific to the examples.
  For both alphabets the rank tests reach all 220 columns at
  degree nine. For the uniform alphabet length five suffices there.
  The logarithmic asymptotic length is proved in Section 2
  independently of those finite ranks.
* The large coefficient tests and the small ordinary interpolation
  tests verify separate parts of the reduction. The Cartesian
  product of all oracle calls on the 306-site or larger coefficient
  embeddings was not enumerated. No run of the general asymptotic
  solver or Lean verification of this note is claimed.

The clause-phase cancellation is related to [Cycle pins,
Theorems 9–11](cycle-pins.md), which concern a different
saturated coefficient. The present construction also forces the
single target cycle and equalizes two different coefficient
tests. [Pair Gauss, Section 9](pair-gauss.md) uses block
interpolation via powers of a fixed matrix. The short positive
words above keep the size per occurrence logarithmic in the
block size. The uniform version preserves the entire labelled
ring, even in calls simulating different signs.
