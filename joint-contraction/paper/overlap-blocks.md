# Joint low digits on overlapping cycles, and where the final carry lives

Use the undeformed model of [Double spin, Sections 5–8](double-spin.md).
Take a connected simple cubic bipartite SAT incidence graph \(G\)
with \(n\) vertices per shore. Write \(V_*\) for its \(2n\) vertices,
\(C\) for the clauses, \(b\) for the forbidden bits and \(\theta\)
for an optional crossing of the two sheets. The target has \(\theta=0\).
Let \(L\) be the binary cycle space of dimension \(n+1\), and let
\(W\le L\) have dimension \(r\) and codimension \(k\ge1\).
Fix a linear section \(a:\mathbb F_2^k\to L\) of the quotient.
For \(J\in L\) let \(B(J)\) be the untouched vertices. Define
\[
 f(x)=2^{-r} \sum_{J\in a(x)+W}
    (-1)^{n+(b+\theta)\cdot J}U(B(J)).
\]
Here \(U\) is (6) of Double spin. The block integrality theorem
there gives \(f(x)\in\mathbb Z\) and the final recovery is
\[
                    \sum_x f(x)=2^{k-1} Z_2(\theta).           \tag{1}
\]
When \(\theta=0\), \(Z_2(0)=Z^2\) for the single-sheet SAT count \(Z\).

## 1. One set of samples for every block

**Theorem 1.** Let \(\Delta_S f\) be the multilinear coefficient
\(\sum_{A\subseteq S}(-1)^{|S|-|A|}f(\mathbf1_A)\).
For \(S\subsetneq[k]\),
\[
                      2^{|S|}\mid \Delta_S f.
\]
For the full set,
\[
             \Delta_{[k]} f\equiv 2^{k-1} Z_2(\theta)\pmod{2^k}. \tag{2}
\]
Both assertions hold in every affine coordinate system on the
quotient, including any choice of origin.

**Proof.** The sum of \(f\) over a \(j\)-dimensional affine
subspace, \(j<k\), is divisible by \(2^j\). Indeed the corresponding
union is one larger block of dimension \(r+j\), still of positive
codimension. Apply the integrality result to that subspace. Expand
the alternating sign on a \(j\)-face as a product of \(j\) factors
\(1-2x_i\), up to a global sign. A term restricting \(t\) bits to
one has coefficient \(\pm2^t\) and face dimension \(j-t\).
Every such product is divisible by \(2^j\) for \(j<k\). For the
whole cube all nonconstant terms are divisible by \(2^k\), leaving
(1) times a sign which is immaterial modulo \(2^k\). \(\square\)

For \(1\le p<k\) one may tabulate or stream the entire function
modulo \(2^p\) in its multilinear basis using at most
\[
                  \sum_{j=0}^{p-1}\binom kj                     \tag{3}
\]
distinct sample locations, independently of how the cycles overlap.
One needs only \(p-j\) bits after the guaranteed division at order
\(j\). The samples themselves require \(p\) bits. For polynomial
space compute each coefficient separately with at most \(2^j\)
queries. One query procedure plus exponent \(O(p\log(2+k/p))\)
therefore suffices for the entire description. This is a compressed
description, not a list of \(2^k\) entries.

The assertion is sharp as a warning about the remaining task.
If \(Z\) is odd, the coefficient at degree \(k\) is nonzero
at exactly the first precision that could reveal the output parity.
Every lower monomial sums to zero modulo \(2^k\) since its sum
has another factor \(2^{k-|S|}\). Consequently dropping the top
coefficient and summing everything else would always predict even
parity. This applies to the actual twist zero.

There is a direct check on what a high-order query means.
The discrete Fourier transform of \(f\) is
\[
     \sum_x (-1)^{\lambda\cdot x}f(x)
                  =2^{k-1} Z_2(\theta+\widetilde\lambda),
\]
where \(\widetilde\lambda\) is any edge functional inducing the
specified quotient character. This follows by replacing each
character by its value on \(J\) inside the defining sum. In
particular the full difference at zero is the all-ones character
sum up to sign. This is an identity in **integers**, and does
not require a division within a modular computation.

## 2. A joint formula that avoids many separate sample calls

For \(F\subseteq V_*\) put \(D=V_*\setminus F\),
\(d(F)=2|F|-e(F)\) with \(e(F)\) the induced edge count.
Let \(\rho_F\) restrict an edge vector to all edges incident with
\(F\). Put \(t_F=\operatorname{rank}(\rho_F|_W)\) and
\(W_F=\ker(\rho_F|_W)\). Write \(R(D)\) for the unsigned common-spin
count with the boundary pins in Double spin (1), taking zero for
a pin conflict. From Double spin (6), summing over \(W\) gives
the following term of \(f(x)\):
\[
  (-1)^{n+|F\cap C|}2^{d(F)-t_F} R(D)\,
  [\rho_F a(x)\in \rho_F W]\,
  (-1)^{(b+\theta)\cdot(a(x)+w_x)}.                          \tag{4}
\]
It is zero unless \(b+\theta\) annihilates \(W_F\). Here \(w_x\)
is any linear lift of \(\rho_F a(x)\) within \(W\) on the
indicated subspace. Indeed each successful system has
\(2^{r-t_F}\) solutions of equal sign. This proves (4).

Let \(h_F\) count the independent equations on \(x\) in (4).
The dimension of the cycles supported on \(D\) gives
\[
 h_F=d(F)-t_F+1-c(D),                                        \tag{5}
\]
where \(c(D)\) counts components. Thus for nonempty \(D\) the
exponent in (4) is at least the number of equations required to
enforce compatibility. For \(D=\varnothing\) the exponent is
\(k-1\). In either case it is nonnegative. Each term in (4)
is a scalar times a signed subspace indicator evaluated by binary
elimination. This is a common representation **across all cosets**.
When a support bound limits \(|F|\), one enumeration suffices for
all requests at that precision.


## 3. Toggling all the cycles on a subgraph at once

Choose a set \(P\) of retained edges, with \(H=G-P\) connected
and spanning. Use \(W=\mathcal C(H)\). Then \(k=|P|\) since
any assignment of the retained edges can be completed by paths
in \(H\). The quotient bits are the actual edge bits \(x_e\)
on \(P\). All cycles inside \(H\) are toggled simultaneously,
including arbitrarily long, overlapping cycles.

**Theorem 2.** Write \(P(F)\) for retained edges touching \(F\),
and \(c_H(D)\) for the number of components of \(H[D]\),
zero on the empty set. In (4) the exact exponent is
\[
                  d(F)-t_F=|P(F)|+c_H(D)-1 .                  \tag{6}
\]
The sign test is consistency of the comparisons \(b+\theta\)
on \(H[D]\). In case of consistency choose any potential \(z\)
there with \(z_i+z_j=b_{ij}+\theta_{ij}\) modulo two. The tests
on \(x\) are
* \(x=0\) on \(P(F)\),
* the selected edges in \(P\setminus P(F)\) have even incidence
  at each component of \(H[D]\).

Each passing word gets the sign
\((-1)^{\sum_{ij\in P\setminus P(F)} x_{ij}(b_{ij}+\theta_{ij}+z_i+z_j)}\)
in addition to the sign outside the bracket of (4).

**Proof.** We have \(W_F=\mathcal C(H[D])\) and
\[
 \dim W_F=e_G(D)-k+|P(F)|-|D|+c_H(D)
          =n-d(F)-k+|P(F)|+c_H(D).
\]
Subtract from \(r=n+1-k\) to get (6). The annihilator of
cycles consists of potential differences by spanning forests.
An even number of exposed demands per component is necessary
and sufficient to complete inside that component by pairing along
paths. Summing the potential over the endpoints of these paths
gives precisely the sign displayed. This proves the claim.
\(\square\)

In particular the surviving terms at precision \(p\) have
\(|P(F)|+c_H(D)\le p\) and all negative cycles of \(H\)
hit by \(F\). This yields a direct shared filter even when there
is no useful packing of short cycles. An important limitation is
that a branch vertex of \(H\) can belong to \(F\) without using
any retained edge.

For **arbitrary** spanning \(H\), including isolated vertices,
replace \(1\) in (6) by \(c_H(V_*)\) and take the retained words
even at each original component. Indeed the quotient now has
dimension \(k=|P|+1-c_H(V_*)\), and the forest argument is unchanged.

## 4. A support bound for overlapping cycles

Select a set \(A\) of variables meeting every clause. Retain the
three edges of every variable in \(A\). The rest of the graph
consists of \(H_0=G-A\) and the isolated vertices of \(A\).
Let \(h\) count variables outside \(A\) whose three forbidden
bits agree. These are physical signs, independent of the twist.
One can put all such variables into \(A\), then add one arbitrary
variable per still uncovered clause. The resulting cycle dimension
depends on the input and can be zero.

**Theorem 3.** For each nonzero term of (4) put \(g=d(F)-t_F\).
Then
\[
                   |F|\le 10g+h.                              \tag{7}
\]
In particular all blocks modulo \(2^p\) have one shared description
constructible in polynomial working space by streaming, with time
\[
     2^{O((p+h)\log_2(2+n/(p+h)))}\operatorname{poly}(n).       \tag{8}
\]
The description is a sum of signed linear tests as in (4). It
supports point queries as well as sums against a character on
any affine subspace, with polynomial work per emitted term.

**Proof.** Write \(T=F\cap C,\ X=F\cap A,\ B=F\setminus(T\cup X)\),
and \(w=|P(F)|\). Then \(3|X|\le w,\ |T|\le w\).
Each mixed variable in \(B\) has a neighbour in \(T\), since
otherwise the three exterior pins conflict. Each clause has at
most two neighbours outside \(A\), so \(|B|\le 2|T|+h\).
Deleting vertices can only reduce the component count by the
number of components fully deleted. Each fully deleted component
of \(H_0\) uses at least three distinct retained edges incident
at its clauses. A singleton clause uses all three, and any other
component has a variable with three distinct clause neighbours.
Different components charge different edges. The isolated
variables lost contribute another \(|X|\). Hence
\[
 g=w+c_H(D)-c_H(V_*)\ \ge\ w-w/3-|X|\ \ge\ w/3 .
\]
Now \(|F|\le 3w+w/3+h\), proving (7). Enumerate only supports
of size at most \(10(p-1)+h\), clamped to \(2n\). Compute the
unsigned pinned count by at most \(2^{|F|}\) trials, then use
binary elimination for (4). The subset bound gives (8).
For an affine query intersect its equations with the term's
tests. An empty intersection or a nonconstant combined sign
contributes zero. Otherwise multiply by the sign and by two
to the dimension of the intersection. This works in integers
before reduction. \(\square\)

For example \(h=0,\ p=O(n/((\log n)^{3/5}\log\log n))\)
put (8) within exponent \(O(n/(\log n)^{3/5})\) for these low
digits. If a query requests a quotient after a division by
\(2^j\), use precision \(p+j\) in this argument unless further
cancellation has been proved. In particular (1) costs \(k-1\)
guard bits. That distinction matters even at one output bit.

## 5. Linear extra divisibility at the physical twist

Take any connected loopless cubic multigraph \(K\) on \(2q\)
vertices, subdivide its \(3q\) edges by clauses and partition
the clauses arbitrarily into triples. Attach one fresh variable
of \(A\) to each triple, as in Double spin, Section 3. Here
\(n=3q,\ r=q+1,\ k=2q\). The words on the retained edges
are precisely the even triples. The two free coordinates per
triple still interact via the components left in the subdivision.
For a projected edge \(e=ij\), let \(\eta_e\) be the sum modulo
two of its two core incidence signs \(b+\theta\). Put
\[
 \ell=\min_{z\in\mathbb F_2^{2q}}
              |\{ij:\eta_{ij}\ne z_i+z_j\}|.
\]

**Theorem 4.** Suppose each original variable has mixed forbidden
bits. For every twist and every triple partition,
\[
 \quad |F|\le 5(g+1),\qquad
  2^{\lceil 2\ell/9\rceil}\mid f(x)\quad\text{for every }x.    \tag{9}
\]
The support bound refers to each surviving term.
At the actual twist zero, take the core sign triples independently
uniform on the six mixed words. With probability at least
\(1-2^{-q/12}\), simultaneously over all partitions and fresh
signs, every block vanishes modulo \(2^{\lceil q/576\rceil}\).

**Proof.** Let \(y=|T\setminus N(X)|\) and let \(c_0\) count
remaining components of the subdivided core, including isolated
vertices. The exponent is exactly
\[
                g=y+2|X|+c_0-1.
\]
Here \(w=y+3|X|\) and \(|T|\le w,\ |B|\le 2|T|\).
This gives \(|F|\le 3y+10|X|\le 5(g+1)\).
If \(c_0>0\) then \(|T|\le 3g/2\). Start with the consistent
potential on the surviving core. All edges outside \(T\) with
both endpoints outside \(B\) are satisfied. Extend it to the
vertices of \(B\) sequentially, choosing a majority among demands
from previously labelled neighbours on edges outside \(T\). At
most one error per added vertex is incurred since degrees are
at most three. Thus \(\ell\le |T|+|B|\le 9g/2\).
If \(c_0=0\) then \(T=C,\ g=3q-|X|-1\ge 2q-1\) and
\(\ell\le 3q\le 9g/2\). This proves (9) termwise.

For any fixed parity word there are at most \(2^{3q}\) ways
to sign the original incidences, since one end determines the
other. Among \(6^{2q}\) choices a union bound over potentials
and error locations gives
\[
 \Pr(\ell\le q/128)
 \le (8/9)^q\sum_{i\le q/128}\binom{3q}i
 \le (8/9)^q(384e)^{q/128}<2^{-q/12}.
\]
For the middle bound weight the binomial expansion by
\(t=1/384\) and use \(1+t\le e^t\).
Here \((9/8)^6>2\) and \((384e)^3<2^{32}\) using \(e<3\).
Hence \(2\ell/9>q/576\) on success. \(\square\)

This holds for each core, regardless of girth. In particular if
the girth grows, a disjoint packing in the core has size at most
\(2q/\operatorname{girth}(K)=o(q)\). The estimate uses a
single character test on the remaining overlapping cycle space.
There is no claim about the girth of the edges added by the triples.

## 6. A one-literal obstruction at zero twist

**Theorem 5.** For every \(q\ge2\) there are two connected simple
cubic formulas on the same \(3q\) variables, all with mixed signs,
differing in just one literal, whose **entire** block tables agree
modulo \(2^q\). Their counts have opposite parity.

Index the cells cyclically. Clause scopes at \(i\) are twice
\((A_i,B_i,Y_i)\), then \((B_i,A_{i+1},Y_i)\). The fresh
variables are the \(Y_i\). Write the *forbidden* triples in
the listed order. Ordinary cells have
\[
                        000,\quad 101,\quad 100.
\]
Cell zero has \(001,\ 11t,\ 100\) for \(t=0,1\).
For fixed \(A_i,A_{i+1}\) sum \(B_i,Y_i\) directly. The ordinary
table and the two special tables are respectively
\[
 M=\begin{pmatrix}2&3\\2&3\end{pmatrix},\qquad
 D_0=\begin{pmatrix}2&3\\3&3\end{pmatrix},\qquad D_1=M .
\]
Taking \(\operatorname{tr}(D_t M^{q-1})\) gives
\(28\cdot5^{q-2}\) and \(25\cdot5^{q-2}\).

For every ordinary cell its two parallel core edges have opposite
parities. Hence the consistency test requires a deleted clause
or a deleted endpoint. Even if the hit is an endpoint, the cell
must contain a clause in \(T\). At \(A_i\) the two ordinary
clauses alone give conflicting pins if both remain, and at
\(B_i\) all three incident clauses are local and mixed.
Thus each ordinary cell costs at least one in \(y+2|X|\).
For \(c_0=0\) the exponent is at least \(2q-1\). Otherwise
\(g\ge q-1\), and equality requires no cost at cell zero.
In particular \(Y_0\notin F\), so its changed sign has no
effect on the pins or unsigned count. The sign of the retained
character can change, which is immaterial times \(2^{q-1}\)
modulo \(2^q\). All other tests agree. This proves the claim
for every one of the \(4^q\) words. \(\square\)

This rules out recovering parity from the wiring and those
residues alone. An algorithm with the original literal signs
can use other information. The next section does exactly that.

## 7. Going directly to the answer on arbitrarily paired ports

Use \(q\) ordinary cells with forbidden triples \(000,101\) on
\((A_i,B_i,Y_i)\). Pair the \(2q\) labelled ports \(A_i,Y_i\)
arbitrarily into \(q\) pairs and assign one pair to each source
\(j\). The third clause at \(j\) forbids \(B_j=1\) together with
the prescribed bits on that pair. Draw a directed arc from
\(j\) to the owner of each port in its pair. This gives a
two-in two-out graph, with loops and parallel arcs permitted.
Write \(N(U)\) for the **set** of sources targeting \(U\).
Let \(\epsilon_i=+1\) if the two prescribed bits *received*
at \(i\) are equal and \(-1\) otherwise. These bits may arrive
from different sources.

**Theorem 6.** The complete undeformed integer count is
\[
 Z=\sum_{U:\,U\cap N(U)=\varnothing}
   (-2)^{|U|}(-1)^{|N(U)|}
   5^{q-|U|-|N(U)|}\prod_{i\in U}\epsilon_i .                 \tag{10}
\]
Thus \(Z\) is always odd, and all coefficients needed for
the low \(p\) bits of the **final** count can be evaluated in
\(2^{O(p)}\operatorname{poly}(q)\) time and polynomial space,
uniformly over the paired wiring. There is no guard-bit charge.

**Proof.** Sum \(B_j\) first. Its two possibilities give
\(1+[A_j\ne Y_j]-[\text{outgoing pair has its prescribed bits}]\).
Select the negative term at each source outside \(T\).
At \(i\notin T\) each unpinned port contributes two. At
\(i\in T\) summing over the free bits gives \(6,3,1\) or \(2\)
for zero, one, or two pins, with the last case depending on the
prescriptions. Use \(6/2^a\) for \(a\) pins on \(T\), and
\(4/2^a\) off \(T\). The total number of pins is exactly
\(2(q-|T|)\). At each doubly pinned site of \(T\) the correction
ratio is \(1-\epsilon_i/3\), since the baseline is \(3/2\).
Consequently
\[
 Z=(-1)^q\sum_T (-6)^{|T|}
       \prod_{i\in T:\,N(\{i\})\cap T=\varnothing}
                       (1-\epsilon_i/3).
\]
Expand the corrections on \(U\). They force \(U\subseteq T\)
and \(N(U)\cap T=\varnothing\). Every other site contributes
\(1-6=-5\), giving (10). This sums all completions before
rounding. In particular a common predecessor is charged once,
even if it provides both pins.

For the running time mark each element of \(U\) by \(z\) and
divide the polynomial by \(5^q\). In the undirected graph on
sites joining adjacent sites and sites sharing a predecessor
the maximum degree is at most six. On sets with no edges
between them the normalized weights multiply, including zeros
for forbidden sets. For the polynomial restricted to \(U\subseteq S\)
take the formal log, with constant input one. By subset inversion
as in [Double spin, Section 12](double-spin.md) the log for the
whole graph is the sum of its subset differences. Disconnected
supports cancel by additivity and a support of size \(j\) first
occurs at degree at least \(j\). Only degrees through
\(d=\min(q,p-1)\) are needed by (10).
Enumerate connected supports by canonical depth-first walks
of length at most \(2d\) from each root. For each support,
enumerate all subsets and subsubsets to compute its difference.
Exponentiate through \(d\), restore \(5^q\), evaluate at one
and reduce. Exact rational arithmetic suffices: coefficients of
degree \(j\) before the log have denominators dividing \(5^{3j}\),
and the log through \(d\) needs at most another \(d!\). Raising
this common denominator to \(d\) and including a further \(d!\)
suffices for the exponential. All magnitudes have polynomial bit
length from the term counts. This proves the time and space claim.

\(\square\)

## 8. The other end of the same polynomial

**Theorem 7.** Let \(a_s\) be the contribution in (10) of sets of
size \(s\). It is zero for \(2s>q\). For even \(q\) on a connected
routing, \(a_{q/2}\) is zero unless the underlying graph is
bipartite. In the bipartite case with shores \(I,J\) it is
\[
         2^{q/2}\left(\prod_{i\in I}\epsilon_i+
                         \prod_{i\in J}\epsilon_i\right).
\]
More generally all **integer** coefficients at \(q-2s\le H\)
or \(s\le H\), \(0\le H\le q\), can be computed in polynomial
space with exponent
\[
 O\left(\log(2+q)+
 \frac{q^{7/8}+(H+1)\log^2(2+q/(H+1))}
      {\sqrt{\log(2+q)}}\right).                              \tag{11}
\]
The running-time inference uses the Boolean contraction bound
and signed comparison filter of [Multiscale filter, Lemma 5 and
Theorem 6](multiscale-filter.md).

**Proof.** Write \(x_i=[i\in U]\). At source \(i\) with targets
\(j,k\) use a local table \(L_i(x_i,x_j,x_k)\). Its rows are
\[
 L_i(1,0,0)=-2\epsilon_i,\quad L_i(1,b,c)=0\ (b+c>0),
 \quad L_i(0,0,0)=5,\quad L_i(0,b,c)=-1\ (b+c>0).
\]
This product is exactly the summand in (10). On a contributing
word, precisely \(4s\) of the \(2q\) arcs have unequal endpoints,
counting arc multiplicities. There are no arcs internal to \(U\),
so each of the four incidences at each selected vertex counts
a different arc. This proves the size bound. Equality forces
opposite values across every arc and there are exactly two such
words on a connected bipartite graph. Each source outside \(U\)
has both targets in \(U\). This gives the displayed formula.

For the upper band require opposite endpoints on all arcs, allowing
at most \(2H\) violations. For the lower band require equal endpoints
with at most \(4H\) violations. Run the two filters separately.
For each use the local baseline
\(L_i(x_i,x_i\oplus\sigma,x_i\oplus\sigma)\), where \(\sigma=1\)
for the upper band and zero for the lower. Expand the product in
differences from this baseline, retaining at most the violation
budget in marked sources. Each nonzero difference needs a violated
outgoing arc and no arc has two sources. Thus on passing words the
expansion is exact, even for words with a zero table factor.
The filter zeros out all failing words. Check \(s\) by bin
subtotals to exclude contributions outside the requested band.
Self-arcs use the actual source bit. Their comparison cost is
constant and can be deducted first, rejecting negative budgets.
Parallel arcs are separately indexed.

For a connected component of size \(b\) use connected tree bins
of size \(O(b^{3/4})\) with \(O(b^{1/4})\) tree cuts. Enforce the
tree test directly. In the ordered bin-pair encoding a marked
source reads at most two targets, so at most twice the budget
in requests suffices. The original table differences are computed
at their sources, including both bits when they coincide.
The signed filter uses \(O(\log(2+b/(H+1)))\) levels, each with
\(O(H+1)\) marks, with the cutoff clamped to the component size
up to constants. Thus the same subset codes as in the cited proof
use \(O((H+1)\log^2(2+b/(H+1)))\) bits in total. The count and
signed-digit guesses have exponent \(O(\sqrt b\log^2(2+b))\).
The local oracle exponent \(O(b^{3/4}\log(2+b))\) fits the
Boolean solver with scale at least \(b^{7/8}\).
For disconnected routings convolve separately in \(s\) or the
nonnegative slack \(b-2s\), using direct enumeration below
\(\sqrt q\) and the same bound on each larger component.
This proves (11). \(\square\)

Taking \(H=O(q/((\log q)^{1/10}(\log\log q)^2))\) meets the
\(q/(\log q)^{3/5}\) target on both bands, and gives the final
answer modulo \(2^{H+1}\). The full integer still needs
\(H<s<(q-H)/2\). For example on an even directed ring with
both outgoing arcs going to the next site and every
\(\epsilon_i=+1\), each independent set of size \(s\) contributes
\(2^s 5^{q-2s}>0\). Every middle size occurs. This example
admits a separate path algorithm, so it only invalidates omission
of the band.

## 9. What the middle retains

There is a precise obstruction to treating (10) as a second
low-degree series in the base five. Its order in five **per
term** is \(q-|U|-|N(U)|\). At order zero the equations are
\[
 x_i=(1-x_j)(1-x_k)
\]
at every source with targets \(j,k\), since an unselected
source must hit a selected site. These are simultaneous NOR
equations. A connected example with exponentially many choices uses an
undirected cycle with both orientations of each edge. Here the
equations require successive selected sites to be two or three
steps apart. For \(q=5t\) concatenate independently the gaps
\((2,3)\) or \((3,2)\) starting at site zero in each length-five
interval. This gives \(2^t\) distinct valid words at \(s=2t\).
With all signs positive the terms at this fixed size and order
all have the same sign. The observation concerns support and
does not preclude collective evaluation. In fact the cycle itself
has a bounded-state transfer algorithm.

There is an alternative exact description of the entire middle.
Let \(P,Q\) be the two permutations of the routing obtained by
alternating two colours around each cycle of its bipartite
source-target graph. Put \(S=Q P^{-1}\). Write \(e_S(U)\)
for the number of arcs of \(S\) with both ends in \(U\), counting
loops. Since
\[
 |N(U)|=|P^{-1}U\cup Q^{-1}U|=2|U|-e_S(U),
\]
equation (10) is equivalently
\[
 \frac Z{5^q}=\sum_{\substack{U\cap P^{-1}U=\varnothing\\
                              U\cap Q^{-1}U=\varnothing}}
       (-2/125)^{|U|}(-5)^{e_S(U)}\prod_{i\in U}\epsilon_i .
\]
The shared-source interaction lives on a collection of cycles,
and the two exclusion systems use the **same** permutations.
A next target is to contract the interactions along \(S\)
while carrying both exclusions. Replacing the two predecessors
by distinct copies would erase exactly the factor \((-5)^{e_S(U)}\).

## 10. Reproduction and scope

Run from the research root with Python 3.13 and assertions enabled.
The first command only needs to be repeated if regenerating the
existing earlier input file.

    python -B experiments/twist_blocks.py
    python -B experiments/overlap_blocks.py
    python -B experiments/overlap_ports.py

* [Block checker](../experiments/overlap_blocks.py) and
  [record](../results/overlap_blocks.json) check the difference
  divisibilities in 581,184 subspace and twist cases, including
  388,512 with odd count. The five standalone examples directly
  count truth assignments, sum cycles via ternary variable states,
  and compute the component tests from pinned supports. In the
  nine-variable example the 64 blocks include five zeros, and
  the minimum nonzero valuation after normalization is two.
* [Port checker](../experiments/overlap_ports.py) and
  [record](../results/overlap_ports.json) test the two collisions
  at \(q=2,3\) with the same three routes. The actual numbers
  of common low bits are two and three. They test (10) on all
  5,860 choices for \(1\le q\le3\), identifying the two orders
  within each outgoing pair and retaining every labelled pin.
  They check both truncated local expansions on every support
  with the exact violation test, and log inversion and direct
  truth counts on seven larger cases. They do not implement
  the asymptotic Boolean solver.
* Sections 1–3 use arbitrary connected simple cubic inputs.
  Sections 4–5 use the hypotheses stated there. Sections 6
  and 7–9 use different local clause patterns. In particular
  the exceptional cell in Theorem 5 is not required to obey
  Theorem 6. These are mathematical proofs and finite checks
  outside the Lean project. The general full-precision running
  time remains open.
