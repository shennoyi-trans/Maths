# What remains at the highest valuation levels

Research note, 15 December 2026. This continues the rational
deformation in [shift-packing](shift-packing.md), Sections 2–4.
The input is the subdivided Boolean SAT root with real edge count
\(M\), packet length \(L=2^a\), and at most \(3M\) padded slots.
Every column is an Eq2 vertex, so there are \(n=M/2\) independently
summed column bits. Write \(G(T)\) for the unmarked scalar with
kernel \(K_{xy}=T/(T-(y-x))\), equal to 1 on the diagonal.
The original polynomial Cauchy deformation is a different function.
Logarithms below have base two. All results are mathematical
derivations with finite tests, without Lean verification.

**Main result.** With the standard pair collision bound \(V_2\le6M\),
the best worst-case number of independent cycles at distance \(L/2\)
is \((2/9+o(1))M\) on the growing uniform schedule. Sections 3–5
give the valuation guarantee and the construction; Section 9 gives
the converse. Sections 6–7 transfer this cancellation to one
integral coefficient and to its entire tail. Section 8 is a separate
time bound for the outer valuation shells. No fast extraction of the
remaining linear-order coefficient is assumed.

## 1. Joint summation on a dyadic annulus

For \(0\le j\le a\), put \(H=2^j,\ D=L/H\), and
\[
 A_j=G(0)+\sum_{\substack{0<|t|<L\\H\mid t}}
             \operatorname{Res}_{T=t} G(T)/T .
\]
The sign in this definition is plus. In particular \(A_a=G(0)\)
and \(A_0=G(\infty)\). Work in the ramified ring with \(\pi^2=2\);
write \(v_\pi(2)=2\). Substitute \(T=2^{j-1}\pi X\). In every
entry with difference \(e\ne0\) use
\[
 \sum_{m\ge0}(e/T)^m\quad (H\mid e),\qquad
 -\sum_{m\ge1}(T/e)^m\quad (H\nmid e).
\]
The diagonal is 1. Each series coefficient of \(X^m\) has valuation
at least \(|m|\) in \(\pi\). The case \(j=0\) uses only the first
expansion. All series are finite Laurent polynomials after reduction
modulo any fixed power of \(\pi\). The constant coefficient of the
contracted series is \(A_j\) by partial fractions, as in Section 4
of the preceding note. In particular \(A_j\) is rational and
two-adically integral, although individual residues need not be.

## 2. An exact divisibility theorem from the column graph

Form a multigraph \(\Gamma_j\). Its vertices are nonempty classes
(packet, slot modulo \(H\)). Each column bit gives an edge between
the classes of its two occurrences. Include loops, parallel edges
and components with a single vertex. Write \(b_j\) for the number
of vertices and \(c_j\) for the number of components. Its binary
incidence rank is \(b_j-c_j\), by the spanning forest argument.
Set
\[
 \kappa_j=n-b_j+c_j.
\]
**Theorem 1.** For every such wiring and all integral row tensors,
\[
                 v_2(A_j)\ge\lceil\kappa_j/2\rceil .        \tag{1}
\]
One can replace \(b_j-c_j\) by the rank of just the class rows
still used after exact row eliminations, e.g. deletion of the
unrestricted unary rows. In (1) the lower bound then uses the
resulting larger nullity.

**Proof.** Modulo \(\pi\) the row inputs are the binary incidence
forms of the column graph: all rows in a class see the sum of
its column bits with multiplicity. Use an invertible binary change
of coordinates on the \(n\) column bits whose last \(\kappa_j\)
directions span the kernel of those forms. For each assignment to
the first coordinates let the remaining independent bits be
\(u_1,\ldots,u_{\kappa_j}\). Each original bit is an affine XOR
in these bits. Its ordinary squarefree integer polynomial has
degree-\(q\) coefficients divisible by \(2^{q-1}\) for \(q\ge1\),
by expanding the product of \(1-2u_i\).

In a row input the degree-one coefficients vanish modulo \(\pi\)
by the kernel condition. For \(q\ge2\), the coefficients are divisible
by \(\pi^{2q-2}\), hence by \(\pi^q\). Thus every support \(S\)
has coefficient divisible by \(\pi^{|S|}\). Affine row factors,
multiplication with \(u_i^2=u_i\), and summation over row outputs
preserve this property, since union size is subadditive.
Summing over the free bits multiplies the support-\(S\) term by
\(2^{\kappa_j-|S|}\). Each resulting term has valuation at least
\(|S|+2(\kappa_j-|S|)\ge\kappa_j\) in \(\pi\). This survives
coefficient extraction and summation over the other bits.
Rationality of \(A_j\) rounds the binary valuation upwards. \(\square\)

**Corollary.** With \(C\) padded slots including blanks, \(b_j\le C/D\).
In particular if \(C\le3M\), then
\[
               v_2(A_j)\ge\left\lceil M/4-3M/(2D)\right\rceil .
                                                               \tag{2}
\]
For \(D=8\) this gives at least \(M/16\). Thus if \(p\le M/16\)
and \(a\ge3\), the desired count is exactly
\[
 G(0)\equiv-\sum_{h=1}^7
  \big(\operatorname{Res}_{T=hL/8}G(T)/T+
       \operatorname{Res}_{T=-hL/8}G(T)/T\big)
     \pmod{2^p}.                                               \tag{3}
\]
All residues on the right must be combined with common denominators.
Every layout obeying the padding bound has this property. No
measure concentration or random choice is used.

For any original formula, take \(p\) equal to one more than the
number of occurring variables. Append fresh forced positive units
until the enlarged size \(M'\) is at least \(16p\), if necessary.
Each unit adds two real edges and exactly one extension of every
solution. Hence \(M'\le\max(M,16p+1)\), the old precision still
suffices, and (3) applies **for every legal packing of the enlarged
instance**. This is a reduction, not a lower bound on algorithms
allowed to simplify or replace the formula. Isolated declared
variables can be restored by a final power of two.

## 3. One full bit per edge-disjoint cycle

**Theorem 2.** If \(\Gamma_j\) contains \(s\) edge-disjoint cycles,
including loops and two-edge cycles, then \(v_2(A_j)\ge s\).
At \(j=a-1\) the maximum degree of this multigraph is two, so
one may take \(s=\kappa_j\).

**Proof.** Fix an integer \(q\ge2\), use \(\eta^q=2\) and formal
radius \(v_2(T)=j-1+1/q\), i.e. \(T=2^{j-1}\eta X\).
The constant coefficient is unchanged, by the same convergent
partial fractions argument. All entries are integral Laurent series
with respect to this valuation. Within an inner class the entries
are 1 modulo valuation \(1-1/q\). For two columns \(y,y'\) in
the same class and a fixed row in a different class the difference
of the entries has valuation at least
\[
 j-1+1/q+j-2(j-1)=1+1/q
\]
by subtracting the two fractions. Both denominators have valuation
at most \(j-1\), with geometric-series inverses after normalization.
Consequently the sum **or** difference of two entries belonging
to the same class has valuation at least \(1-1/q\). This includes
two zero entries outside the packet.

Use one independent flip variable per selected cycle. Hold all
other coordinates fixed by fixing one representative of a coset of
the flip space. Every column bit now depends on at most one flip,
as a literal or a constant. Every row input is therefore affine
in the flips. For a given flip, its coefficient is a signed sum
of entries paired within classes because the cycle is even at
every vertex. Its valuation is at least \(1-1/q\).
Multiplying the factors and summing over flips as in Theorem 1
gives valuation at least \(s(1-1/q)\). Take \(q>s\) and \(q\ge2\);
the rational constant coefficient then has valuation at least \(s\).
This use of an auxiliary radius is only in the proof. \(\square\)

## 4. Constructing triangles on the actual root

**Theorem 3.** Take the growing parameter schedule of Section 1 of
[shift-packing](shift-packing.md), with \(r=2^u,\ a=2u\) and
\(u=\lfloor\sqrt{\log M/64}\rfloor\). Given any subdivided SAT
root of maximum row degree three, one can construct in polynomial
time a legal packing, with the usual collision bound and the
minimum common rounded height for its labels, such that
\[
             v_2(A_{a-1})\ \ge\ M/6-O(M^{35/64}).             \tag{4}
\]
In particular all but the two poles at \(t=\pm L/2\) drop out
jointly modulo every power of two through this bound.

Orient each unsubdivided edge once, e.g. by vertex index. One
Eq2 column gives the ordered triple of full labels of its two
row owners and itself. Its row owners are distinct. Let
\(F=r^a\le M^{1/32}\), and write \(X_\gamma,Y_\xi\) for the
counts of ordered row-column pairs and oriented triples respectively.
For independent uniform vertex labels let \(V_2,V_3\) be the
respective sums of squared deviations from \(M/F^2,n/F^3\).
In the pair sum, at most \(4M\) ordered pairs of incidences meet,
including self-pairs. In the triple sum at most \(5n\) ordered
pairs of columns have an owner in common. Disjoint pairs give
zero covariance. Thus \(\mathbb E(V_2+V_3/2)\le4M+5n/2<6M\).
Fix the labels by conditional expectation, evaluating coincidence
probabilities over at most six vertices at a time. This gives
\(V_2\le6M,\ V_3\le12M\), and
\[
          \sum_\xi|Y_\xi-n/F^3|\le \sqrt{12M F^3}.
\]
This bound alone is not a bound on the loss from trimming **all**
types down to a common minimum. Instead trim only within each of
the following orbits.

Write a triple as
\(((A,u_0),(B,v),(C,w))\), with low words \(A,B,C\) and
top symbols \(u_0,v,w\). Low words use bitwise XOR. Apply
\[
 \tau:\quad
 (A,B,C;\ u_0,v,w)\longmapsto
 (B,A\mathbin{\rm xor}B,C;\ w,u_0,v).
\]
This is a permutation of order dividing three. For a column and
its successor the right row of the former and the left row of
the latter have identical low row labels \(B\), identical low
column labels \(C\), and reversed high pairs \((v,w),(w,v)\).
For an orbit of length three use the minimum count in the orbit
to make disjoint triples of actual columns. A fixed type uses
groups of three distinct columns of that type. At most
\(3\sqrt{12MF^3}+2F^3\) columns are left over: for each three-orbit
the trimming loss is at most three times its sum of absolute
deviations from the common mean.

To install an adjacency put those two incidences in slots at
distance \(L/2\) in one packet. This pairs them as a vertex of
\(\Gamma_{a-1}\). Under the standard full inventory construction
slots are already partitioned into such pairs. The involution on
ordered label pairs exchanges only their top symbols. For two
different partner classes of common height \(H_{\rm pad}\) there
are exactly \(H_{\rm pad}\) slot pairs joining them. A self-partner
class has \(H_{\rm pad}/2\) pairs. Every request consumes one
incidence of each partner, or two of the same self-partner.
Hence all requests fit, since the number of real incidences in
each class is at most the padded height. Put the remaining real
edges in the free slots of their own classes. This preserves
every orientation, every original owner and all port loads.
Each installed triangle is a component on three different slot
pairs. Apply Theorem 2 and \(F^3\le M^{3/32}\) to obtain (4).

For \(p\) below the bound in (4), the exact formula is
\[
 G(0)\equiv -\operatorname{Res}_{T=d}G(T)/T
             -\operatorname{Res}_{T=-d}G(T)/T\pmod{2^p},
 \qquad d=L/2.                                               \tag{5}
\]
For general original precision \(p\), one may again append fresh
forced units, now up to \(M'\ge 7p\) real ports for sufficiently
large \(M'\). The precision remains \(p\). The two residues in
(5) are added before binary reduction.

## 5. Improving the guaranteed number of bits by correlated labels

**Theorem 4.** In Theorem 3 one can instead guarantee
\[
          v_2(A_{a-1})\ge 2M/9-O(M^{23/24}).                 \tag{6}
\]
This uses correlated row labels only in their highest coordinate.
It maintains the pair potential bound \(6M\). In particular, for
a formula in which every occurring variable occurs at least three
times, \(p=n_{\rm var}+1\le M/6+1\), so (5) applies directly for
large inputs without appending any forced variables.

Partition the old row graph into blocks of size \(O(K)\), with
\(K=\lceil M^{1/24}\rceil\). In each connected component take a
rooted spanning tree. In postorder send the unassigned remainder of
a subtree to its parent if it has fewer than \(K\) vertices. Otherwise
make this remainder, including its subtree root, a new block. Each
such block has at most \(3K\) vertices and is connected. Make the
last nonempty remainder its own block. A component on fewer than
\(K\) vertices is entirely internal. For the large components the
number of blocks is \(O(M/K)\), so their internal edges number
at least their vertex count minus \(O(M/K)\). Since maximum degree
is three, the total number \(m\) of internal columns satisfies
\[
                  m\ge 2n/3-O(M/K).
\]

Use one independent uniform top symbol per block for the row labels,
independent uniform low words per row owner, and independent full
labels per column. Internal triples have uniform law on the types
with \(u_0=v\); external triples are uniform on all types. Write
\(V_{\rm int},V_{\rm ext}\) for their separate squared deviations
from these means. Independence of the primitive random choices
gives
\[
  \mathbb E(V_{\rm int}+V_{\rm ext})\le 18Kn.
\]
Indeed a column touches at most two blocks, with at most \(18K\)
columns incident to their union. The estimate also includes all
self-pairs. For the ordered label pairs on incidences,
\[
 \mathbb E V_2\le 4M+9KM r/F^2.
\]
For an incidence pair sharing an original owner the crude \(4M\)
bound still applies. With distinct owners but row vertices in the
same block, label agreement has probability \(r/F^2\). All other
disjoint pairs give zero covariance. Since \(F=M^{1/32-o(1)}\)
and \(r=M^{o(1)}\), the extra term is \(o(M)\).
Fix all choices by conditional expectation on
\(V_2+(V_{\rm int}+V_{\rm ext})/(10K)\), of mean below \(6M\)
eventually. This gives \(V_2\le6M\) and
\(V_{\rm int}+V_{\rm ext}\le60KM\). Each conditional coincidence
can still be evaluated in polynomial time, with at most a constant
number of primitive symbols and words to expose.

Use the triangle construction on external columns. On internal
columns use the involution
\[
        (A,B,C;\ u_0,u_0,w)\mapsto (A,B,C;\ w,w,u_0).
\]
Pair two columns in partner types, or two different columns of a
fixed type. Match left to left and right to right. The two column
edges give a parallel pair, hence one binary cycle from two
columns. Trim each orbit independently as before. All requests
are for the same top-slot involution, so the slot inventory proof
of Section 4 works without a second stock. Cauchy–Schwarz bounds
the total leftovers by \(O(\sqrt{KMF^3}+F^3)=o(M^{23/24})\).
Therefore the installed cycle count is at least
\[
       m/2+(n-m)/3-O(\sqrt{KMF^3}+F^3)
       \ \ge\ 4n/9-O(M^{23/24}).
\]
This proves (6). The asymptotic constant describes this construction,
without an optimality claim. For arbitrary \(p\) one may enlarge to
\(M'\ge5p\) by forced units if needed. The much slower decay of
the error in (6) makes actual cycle counts preferable on finite inputs.

## 6. Merge both top poles at the original precision

The previous statements remain true for \(A_j\) with an additional
scalar multiplier in the contraction whenever that multiplier is
integral in the annular expansion used in the proof. In particular
take \(j=a-1,\ d=2^j\), and let \(m\) count the double-occupied
cells at distance \(d\). The numbers of positive and negative hits
are both \(m\). Put
\[
 W(T)=\left(\frac{d+T}{d-T}\right)^m .
\]
On the annulus of Theorem 2, \(d/T\) has strictly positive valuation,
so \(W\) is a unit there. It has \(W(0)=1\), and it cancels all
poles at \(-d\), including those before summing. This does not
change the input formula or require any extra slots.

Use the dimensionless parameter \(z=T/d-1\). In every occupied
pair scale its lower row by \(z\) and its upper row by \(2+z\).
Leave singleton rows unscaled. Denote the resulting contraction by
\[
 C(z)=z^m(2+z)^m G(d(1+z)).
\]
In a lower row with own bit \(X\) and opposite bit \(Y\), the
scaled linear form, retaining only those two columns, is
\(zX+(1+z)Y\); the upper form is \((2+z)Y+(1+z)X\).
Scale the affine constants as well. All other off-diagonal entries
have \(e\ne0,\pm d\), hence
\[
 K_e=\frac{c_e(1+z)}{1+c_e z},\qquad
 c_e=\frac d{d-e}\in2\mathbb Z_{(2)} .
\]
All computations at this point are integral. If there are \(s\)
edge-disjoint cycles in \(\Gamma_{a-1}\), then
\[
 \boxed{\displaystyle
 G(0)\equiv(-1)^{m+1}[z^{2m-1}]\frac{C(z)}{1+z}
                      \pmod{2^s}.}                             \tag{7}
\]
Indeed, the modified annular constant term has valuation at least
\(s\) and equals \(G(0)\) plus just the residue at \(d\).
The differential there is
\((-1)^m z^{-2m} C(z)\,dz/(1+z)\). This also fixes the sign.
For \(m=0\) the conclusion is vacuous at \(s=0\).
Equation (7) needs only \(p\) bits when \(p\le s\), even if the
two separate unmodified residues have negative valuations.

This single coefficient still has order \(\Theta(M)\) in the
constructed layouts. The paired terms retain both original bits
at constant order, in reverse order modulo two. More precisely,
modulo two the two-by-two linear block is
\[
                  \begin{pmatrix}z&1+z\\1+z&z\end{pmatrix}
\]
with determinant 1. At \(z=0\) the bits are exchanged, at
\(z=-1\) the diagonal is restored modulo two. Thus no reduction
of the full local linear rank follows merely from merging the poles.

## 7. How much of the series really survives

**Theorem 5 (coefficient bound).** Write \(C(z)=\sum_{\ell\ge0}
C_\ell z^\ell\) as in Section 6, keeping all nonpaired entries.
Then for all \(\ell\ge0\)
\[
         v_2(C_\ell)\ge\max(0,\ell-2m+s).                       \tag{8}
\]
In particular the answer at any requested precision \(p>0\) is
\[
 G(0)\equiv(-1)^m\sum_{\ell=0}^{2m-s+p-1}(-1)^\ell C_\ell
                                                  \pmod{2^p}.   \tag{9}
\]
No condition \(p\le s\) is needed in (9) and the original network
need not be enlarged. The edge case \(m=0\) is included.

**Proof.** Use \(z=Y/\eta^{q-1}\) with \(\eta^q=2\) and \(q\ge2\).
Then \(T=d(1+z)\) has valuation \(a-2+1/q\). All valuation claims
in the proof of Theorem 2 still hold coefficientwise in the Laurent
variable \(Y\). Indeed \(T^{-1}\) expands about the leading
\(dY/\eta^{q-1}\), and \(T-e\) has an invertible leading
monomial since the two valuations differ. Thus the **whole**
series \(G(d(1+z))\) has coefficient valuations at least
\(s(1-1/q)\) in this expansion. Multiplying by \(z^m(2+z)^m\)
lowers the bound by \(2m(1-1/q)\). This is also the expansion of
the regular series \(C(z)\) at the substituted argument: all
remaining denominators \(1+c_e z\) have geometric ratios of
strictly positive valuation. The degree-\(\ell\) coefficient in
\(Y\) is \(C_\ell\eta^{-(q-1)\ell}\). Hence
\[
 v_2(C_\ell)\ge(\ell-2m+s)(1-1/q).
\]
Let \(q\) increase, or take it larger than \(|\ell-2m+s|+1\)
and use integrality of the valuation. This proves (8).
Since \(C(-1)=(-1)^m G(0)\), (9) follows. \(\square\)

In particular, the coefficients of \(C(z)/(1+z)\) alternate
between the two signs of the count modulo \(2^p\) from degree
\(2m-s+p-1\) onwards. Multiple late windows of this quotient
therefore contain no independent data. In the opposite direction
the saving from (8) is at most \(m\), since \(s\le m\).
The cutoff \(2m-s+p\) is always at least \(m+p\).
At full density it is still linear. The proof controls truncation,
not the cost of obtaining a late coefficient.

### A sharp family for the slope estimate

For each packet of length \(L\) use the two slots \(0,d\) for
one positive unit clause and its unary companion, with the same
column bit. Their cell is a loop. After scaling their contribution
is \((2+z)(1+2z)\), with degree-two coefficient 2. Taking \(m\)
independent such packets gives \(s=m\) and
\(v_2(C_{2m})=m\), attaining (8). This is a local example; for
arbitrarily many such packets one can take \(L=2\), whose slots
are full. It is not a claim about tightness for growing packet
length and the mixed triangle construction.

## 8. Time accounting away from the last pair

The following results complement the cancellation theorems. They
apply when individual residue values are wanted, or when the layout
has already been fixed. Let \(R=\log M,\ p=O(M)\).

### A smaller loss for individual residues

At a nonzero pole \(t\) write \(i=v_2(t),\ h=a-i,\ D=2^h\).
Use \(T=t+Lz\) and multiply **all** rows by \(2^h\), with an
additional factor \(z\) for hits.
Then \(2^h T/L=T/2^i\) is integral and all non-hit denominators
have valuation at most \(a\). The geometric ratios
\(L/(t-e)\) are integral; zero valuation is fine for formal series.
If \(m_t\) rows hit, the scaled contraction is
\(B=2^{hM}z^{m_t}G(t+Lz)\). Since \(dT/T=2^h dz/(T/2^i)\),
\[
       \operatorname{Res}_{T=t}G(T)/T
       =2^{-h(M-1)}[z^{m_t-1}]B/(T/2^i).                     \tag{10}
\]
This needs \(P=p+h(M-1)\) bits and no per-hit extra precision.
The old Section 3 crossing denominators still have valuation at
most \(i\). Its Newton weight estimate therefore still applies.
The old denominator bound exceeded this one by \(i m_t+
m_t-1\) bits. In particular, with uniform \(\log r=\Theta(\sqrt R)\)
the time target now holds whenever
\[
                  D\ge R^{3/5}\log R .
\]
Indeed \(B_{\rm bits}=O(r^2+M\sqrt{(1+h)/D})\) and the inner
solver divides the second term by \(\Theta(R^{1/4})\). The
function \((1+\log D)/D\) decreases for \(D\ge2\).

### Nonuniform label inventory

One can further improve the range for one new packing. In the
packet proof use an alphabet of size \(r_h=2^{b_h}\) at bit \(a-h\).
Its only effects on inventory are to replace \(r^{2a}\) by
\(\prod_h r_h^2\) and the per-group load by \(3M/r_h\) at that
coordinate. Uniform independent words, class collision bounds,
and slot involutions are unchanged. In particular Theorems 3–4 also
apply if word sizes and their growth are adjusted, as specified
below. This uses a variant of the label schedule, not the fixed
alphabet of the original source.

Let \(h_*\) be least with \(2^{h_*}\ge R^{1/10}\log R\).
Use \(a=2\lfloor\sqrt{R/64}\rfloor\), and put
\[
 b_h=\lceil R^{1/3}\rceil+
 \begin{cases}
 \left\lceil 2^{-10}R\,2^{-(h-h_*)/2}\right\rceil&h\ge h_* ,\\
 0&h<h_* .
 \end{cases}
\]
The total is \(o(R)+R/[1024(1-2^{-1/2})]<R/64\)
eventually. Thus all packing requirements hold. For \(h\ge h_*\),
\[
 \frac{(1+h)R^{11/10}}{2^h b_h}
 \le 1024\,\frac{1+h_*+(h-h_*)}{\log R}\,2^{-(h-h_*)/2}=O(1).
\]
The enumerative group reduction of
[joint-contraction](joint-contraction.md) now costs
\[
 2^{O(r_h^2\log M+M/r_h+L\log M+
              M\sqrt{(1+h)/(2^h b_h)})}
        =2^{O(M/R^{11/20})}.
\]
For detail on the inner call, use scale
\(S=\lceil C M\sqrt{(1+h)/2^h}\rceil\), which is
\(M^{1-o(1)}\), and inner parameter \(v=\lfloor b_h/4096\rfloor\).
The group degree is \(O(r_h+S/\sqrt{r_h})\) and \(r_h^2=o(S)\).
One can take the inner maximum degree bound \(C'S/\sqrt{r_h}\).
The crucial packing checks are \(2^{96v}\sqrt v=o(\sqrt{r_h})\)
and \(2^{52v}=o(S/\sqrt v)\), even for polynomial \(r_h\).
The remaining depth and inherited-precision estimates use only
\(\log S=O(v^3)\), so the same proof goes through. In particular
all calls and group-entry evaluations take polynomial space.
Fewer than \(2^{h_*}\) nonzero locations are excluded: they are
multiples of \(2^{a-h_*+1}\) with absolute value below \(L\).
Hence the excluded count is \(O(R^{1/10}\log R)\).

To retain also the exact word-size hypothesis of Theorems 3–4,
add unused alphabet bits at \(h=2\) until \(\sum b_h=\lfloor R/32\rfloor\).
Here \(b_1=o(R)\) and \(F=2^{\lfloor R/32\rfloor}\); the low-label
XOR and every adjacent-pair matching argument remain valid. Those
extra bits are used in the labels, but are not needed for the time
estimate above. Alternatively use the original uniform choice in
Sections 4–7 without modifying the label schedule.

### Why extending just this cost bound fails

The sufficient estimate in the last display would require
\(b_h=\Omega((1+h)R^{11/10}/2^h)\) to certify the remaining
individual terms by that same expression. Already \(h=1\) would
require more than \(O(R)\) bits. The available inventory satisfies
\(2\sum b_h+a\le R\). This is an obstruction to a particular
upper-bound calculation. A different algorithm for the final
coefficient, exploiting cancellation within it, is still required.

### Joint shells remove the logarithm

In fact the logarithm in the exceptional count is unnecessary
when one asks for **sums** over valuation levels. We can evaluate
\(A_j\) at the final precision \(p\) by the following Newton
factorization. For \(j<a\) use group bit \(j\) and tile stride
\(2^{j+1}\), with the annulus \(v_2(T)=j-1/2\) from Section 1.
The \(b\)-th column difference of a row on one crossing tile
is
\[
      \frac{T\,2^{(j+1)b} b!}
       {\prod_{\ell=0}^b(T+x-y_0-2^{j+1}\ell)} .
\]
Each denominator has valuation at most \(j-1/2\), including at a
diagonal position. Its inverse has a convergent Laurent expansion
after removing the leading monomial. Thus the valuation is at least
\(3b/2+v_2(b!)\). The zeroth mode is free; the number of joint
exponent choices for those modes is at most
\(\binom{M+q}{q}\) with \(q\le6M/D\) tiles. Its logarithm is
\(O((M/D)\log(2D))=O(M/\sqrt D)\). Higher modes use weights \(b\)
and precision \(p=O(M)\), giving the same bit bound. The argument
is valid for small \(j\) too, since the expansion of a diagonal
entry is exactly one.

More explicitly allocate both the total zeroth-mode count and
the positive-mode weight per unordered group pair. Encode the
two lists separately by enumerative ranks. Their products are
bounded by the global counts above for fixed allocations. At each
group the same argument with incident tile count \(O(M/(r_hD))\)
gives degree \(O(r_h+M/\sqrt{r_h D})\); for free modes use the
bound with \(M\) total occurrences and the incident tile count.
All Laurent polynomials truncate to \(|m|<2p\), since coefficients
have \(\pi\)-valuation at least \(|m|\), also after finite
differences, local products and summation. Enumerate one Laurent
degree per group summing to zero, one of the two basis coordinates
and a binary digit per group. Multiplication of those basis
elements is performed after the inner integer contraction. This
is the same digit reduction with polynomially many choices per
group. Oracle space and the remaining time estimates are unchanged.

Now set \(h_*=\lceil(\log R)/10\rceil\) in the nonuniform schedule.
The sufficient estimate is \(R^{11/10}/(2^h b_h)=O(1)\), with
no \(1+h\) in the numerator. Thus the target time covers all
\(A_j\) with \(L/2^j\ge 2^{h_*}\). Taking differences
\(A_j-A_{j+1}\) gives complete valuation shells, leaving fewer
than \(2^{h_*+1}=O(R^{1/10})\) locations inside. This statement
does not give each individual outer residue. For the layouts of
Sections 4–5 at sufficient cycle count, (5) already bypasses even
this outer calculation. The shell estimate is useful for other
wirings and precisions.

## 9. A matching upper bound on the worst-case cycle certificate

The constant \(2/9\) in Theorem 4 is asymptotically optimal for
the number of disjoint cycles guaranteed at the last pair, under
the standard pair collision bound and the growing alphabet. This
is a limit of that certificate, not of the actual valuation.

Use \(N\) three-port clauses, \(N\) variables each occurring three
times and \(3N\) columns, so \(M=6N\). There exist simple cubic
bipartite graphs of this type such that every subset of at most
\(3M/r\) row vertices spans at most
\((1+o(1))\) times its own size in edges, uniformly. Here are
details to make this existence assertion self-contained.

Superpose three independent random perfect matchings. For a fixed
subset of size \(k\) with left and right parts of sizes \(x,y\),
the probability of at least \(\ell=\lceil(1+\epsilon)k\rceil\)
internal edges is at most
\(\binom{3x}{\ell}(y/N)^\ell\). Within each matching the requested
images are sampled without replacement. Multiplying by
\(\binom{2N}k\le(2eN/k)^k\) and using \(\binom{3x}{\ell}\le8^k\)
gives at most \([16e(k/N)^\epsilon]^k\). For
\(\epsilon=1/\sqrt{\log r}\) and \(k\le18N/r\), the bracket is
uniformly \(o(1)\). Summation gives failure probability \(o(1)\).

Simplicity has probability bounded below by a positive constant.
Condition on the first matching and then on a disjoint second
matching. For a forbidden board of one or two disjoint permutation
matrices, write \(b=1,2\). For every fixed \(j\), the number of
unordered nonattacking \(j\)-sets is
\((bN)^j/j!+O_j(N^{j-1})\), since every cell conflicts with only
constantly many others. The probability of hitting all cells of
such a set is \(1/(N)_{\underline j}\). Hence odd Bonferroni
truncations approach the corresponding partial sums of
\(\exp(-b)\), uniformly over the board. A sufficiently long fixed
odd truncation gives a positive lower bound. Apply this twice.
One can choose different literal signs on clauses with identical
neighbourhoods, since at most three clauses share a neighbourhood.

For any legal layout of this graph, let \(m\) count original edges
whose two row owners share the high symbol. Each symbol class has
at most \(3M/r\) vertices by the load bound. The small-set property
implies \(m\le(1+o(1))2N\). Every column on a loop or a two-edge
cycle of \(\Gamma_{a-1}\) must be such an internal edge: at each
endpoint of the column the row's high symbol equals the neighbouring
column's high symbol, and that neighbour is the same at both ends.
A loop moreover requires the high row and column symbols to coincide
on both incidences. The number of such incidences is at most
\[
       M/r+\sqrt{6M F^2/r}=o(M)
\]
by Cauchy–Schwarz on the diagonal high-symbol classes and the
collision potential. If \(l\) is the loop count, the total cycle
count is at most
\[
       l+(m-l)/2+(3N-m)/3
       \le 4N/3+o(N)=(2/9+o(1))M .
\]
Combining this with Theorem 4 establishes the asserted worst-case
constant for this specific cycle method. Stronger cancellation
could still occur between different terms of a coefficient.

## 10. Finite checks

Run from the research directory with Python 3. Only the three
corresponding JSON records under results are written.

    python -B experiments/top_triangles.py
    python -B experiments/top_annulus.py
    python -B experiments/merged_top.py

The first script builds the actual slot inventory and verifies each
complete label, port occurrence, group load, height and potential.
It independently reconstructs the cycle components. It uses seeded
labels passing the potential checks, and \(K=16\) for the finite
correlated tests, not the asymptotic choice or the deterministic
conditional-expectation algorithm. For the same 98,304-edge root
at \(r=2,a=2\), triangles alone certify 16,035 bits including
incidental cycles. Correlating the top coordinate yields 21,225 bits,
above the 16,385 needed. For \(r=2,a=3\) another root of the same
size gives 15,282 and 20,486 bits respectively. These are graph
certificates, not direct evaluations of those large counts.

The second script uses 40 small signed SAT configurations, including
empty slots. It compares 122 annular constant terms at seven bits
by exact rational residues, direct Laurent convolution and tiled
Newton differences. It checks the binary incidence nullity, (1)
and the full cycle bound at maximum degree two. For example,
\(L=4\), slots \(0,1,4,5;2,3,6,7\) with positive signs give
\(A_1=439390755952/6834375\) with valuation four for four loops.

The third script checks 1,920 signed configurations including ones
with zero cycle count, testing (8) through degree \(2m+10\)
modulo 256 and (9) at precisions 1 through 8. On the 1,264 with
positive cycle count it additionally tests (7) at the certified
precision. The finite tests use algebraic fixtures; they do not
establish asymptotic or time bounds on their own.
