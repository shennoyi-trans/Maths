# Balancing the two incident requirements in the cycle expansion

We use the counting-point expansion of [Cycle pins, (11)](cycle-pins.md)
with \(a_i\) as reference. The following bound works on the original
simple cubic incidence graph, with arbitrary signs. It uses a different
comparison on the stationary wires.

Write clause \(i\) with variables \(i,\tau i,\pi i\) and forbidden
word \((a_i,b_i,c_i)\), where \(\pi,\tau\) are permutations. Put
\[
 q_{\tau i}=a_{\tau i}\mathbin{\oplus} b_i,\qquad
 D=\{j:q_j=1\}.
\]
It matters that the mark is on the **head** of the stationary edge.
At the counting point the selected rows \(s\in\{0,1\}^n\) request
the variables \(u_j=s_{\pi^{-1}j}\). A nonzero term obeys
\(s_j+u_j\le1\). Write
\[
 \delta_j=1-s_j-u_j,\quad d=\sum_j\delta_j=n-2|s|,\quad
 e_i=[s_i\oplus s_{\tau i}\ne q_{\tau i}],\quad K=\sum_i e_i .
\]
Each selected row forces its two incident stationary variables to
their forbidden bits. At \(j=\tau i\), if \(\delta_j=0\), the value
is \(a_j\) for \(s_j=1\) and \(1-a_j\) otherwise. Consequently
\(s_i e_i\le\delta_{\tau i}\). In fact \(s_i e_i=1\) requires
\(q_{\tau i}=0\), because a defect forces \(s_{\tau i}=0\).

## 1. A signed identity

**Lemma 1.** On every nonzero summand,
\[
 K=\sum_{j\in D}(1-2s_j)+2\sum_i s_i e_i .                    \tag{1}
\]
Indeed \((1-2s_i)e_i=s_{\tau i}-s_i+q_{\tau i}(1-2s_{\tau i})\)
by the binary truth table. Sum and telescope around the stationary
cycles. The equality itself holds for every binary word.

Let \(J\) be the number of unmatched marked vertices in a maximum
matching of marked neighbours on the \(\pi\)-cycles. Equivalently,
count odd runs of ones in \(q\) read in matching order, with an
all-one cycle contributing its length modulo two. An adjacent pair
\((\pi^{-1}j,j)\) contributes
\(2(1-s_{\pi^{-1}j}-s_j)=2\delta_j\). A singleton contributes at
most one. The charged defects are marked, whereas the last term in
(1) charges only unmarked defects. We obtain
\[
                K\le J+2d .                                  \tag{2}
\]
In particular, when **every** stationary pair disagrees, \(K=d\)
exactly, by (1) and the absence of unmarked defects. Arbitrarily
many changes of spin can be cheap when measured against flips.

## 2. A computable refinement using the whole matching orbit

Pick any real vector \(w\) on the matching edges, indexed by head.
For \(x_j=1-2s_j\) one has \(x_{\pi^{-1}j}+x_j=2\delta_j\).
Thus
\[
 \sum_j q_j x_j
 =\sum_j(q_j-w_j-w_{\pi j})x_j+2\sum_j w_j\delta_j .          \tag{3}
\]
For \(H\ge0\) define the certificate cost
\[
 B_H=\min_{w\in\mathbb R^n,\;\lambda\ge0}
 \left(\sum_j |q_j-w_j-w_{\pi j}|+2H\lambda\right),
 \qquad w_j\in\mathbb R,\quad
 \lambda\ge0,\quad w_j+1-q_j\le\lambda\quad(\forall j).
\]
Only \(\lambda\) is constrained to be nonnegative. This is a rational
linear program by adding epigraph variables. Every feasible choice
upper bounds \(K\) for every nonzero term with \(d\le H\). Choosing
unit weight on the disjoint matched pairs and zero elsewhere gives
\(B_H\le J+2H\) using \(\lambda=1\). For \(q=1\) the constant weight
\(1/2\) gives \(B_H\le H\). Negative weights can connect separated
marks through unmarked sites. For example the pattern 1001 repeated
with an extra two zeros per period, in the order 100100, has no
adjacent marked vertices. Give the three edges from the first mark
to the second weights \(1,-1,1\) and the other three zero. This has
zero residual and \(\lambda=2\), so \(B_H\le4H\).

An even simpler exact test at \(H=0\) is the sum over even matching
cycles of the absolute differences of the numbers of marks of the
two parities. On an odd cycle \(w_j+w_{\pi j}=q_j\) is solvable
uniquely, and a nonzero saturated word is impossible there anyway.
On an even cycle the alternating sum of any residual is invariant,
giving the lower bound. Place that entire residual on one vertex
with the appropriate sign, then solve by alternating recursion.
This proves equality. In particular a zero certificate at saturation
forces every stationary edge and every matching edge to satisfy its
prescribed comparison, even for highly mixed stationary signs.

## 3. Exact full-precision algorithm for the band at zero

**Theorem 2.** Let \(h=\min(n,H)\), and set
\(k=\min(2n,h+\lfloor B_h\rfloor)\). The entire band of the
integer expansion \(0\le d\le h\), separately by degree, takes
polynomial space with time exponent
\[
 O\left(\log(2+n)+
 \frac{n^{7/8}+(k+1)\log^2(2+n/(k+1))}
      {\sqrt{\log(2+n)}}\right).                              \tag{4}
\]
The bound also holds with any certified upper bound in place of
\(B_h\). Thus \(J+3h\) is an elementary sufficient budget. In
particular for \(J=0\) we reach the \(11/20\) target through
\(h=O(n/((\log n)^{1/20}(\log\log n)^2))\). There is no restriction
on the number of matching or stationary cycles.

**Proof.** Use the comparison graph with an occurrence for every
\(\pi\)-edge preferring a flip, and one for every \(\tau\)-edge
preferring change \(q_{\tau i}\). A contributing word has exactly
\(d\) matching violations and \(K\) stationary violations. By (3)
every contributing word in the band passes the test of at most
\(k\) total violations. Apply the signed comparison version of
[Multiscale filter, Lemmas 1, 2 and 5](multiscale-filter.md),
componentwise. Here is the verification that the original scalar,
including all signs and zeros, uses the same budget.

Retain the original ordered two by two matrix of [Cycle pins,
(11)](cycle-pins.md) at every site. Its only remote argument at
the counting point is \(u_j=s_{\pi^{-1}j}\), as the slope of a
selected row is a public signed constant. Expand each matrix into
the baseline at \(u_j=1-s_j\) plus its difference at the real
argument, respecting the order. Through \(k\) differences this is
exact on passing words since each difference requires a matching
violation. On failing words the *entire* truncated product is
multiplied by zero by the nested integer filters. The spanning
tree test used by these filters is enforced separately. Thus no
projection onto a subset of the trace paths is being assumed.

Take a spanning tree containing all but one edge per stationary
cycle. Bins of size \(O(n^{3/4})\) cut \(O(n^{1/4})\) such edges,
including the closing edges since their corresponding paths are
disjoint. Send the actual trace index at each cut. Count \(|s|\)
by bin subtotals. The two lists have total degree four and the
signed filter uses \(O(\log(2+n/(k+1)))\) levels, each with
\(O(k+1)\) marked comparisons. The subset codes, digit reduction
and Boolean solver in [Multiscale filter, Theorems 3 and 6](multiscale-filter.md)
now give (4). In the disconnected case use the same global cap on
each component, clamped to its size in edges. All nonzero component
terms have nonnegative defect and violation counts, so convolution
and truncation preserve the requested coefficients. Work on components
one at a time. Below size \(\sqrt n\) direct enumeration suffices,
and otherwise the logarithms in the denominator are comparable to
\(\log(2+n)\). This proves the bound. \(\square\)

## 4. Dense shared reads, including repetitions

Use the same slots for rows and their matched columns as in
[Cycle pins, Lemma 1](cycle-pins.md). Write \(W\) for the real
matrix of the deformation, with columns indexed by physical
variables. With \(Y_j=[X_j\ne a_j]\) and
\(K_{ij}=(2c_i-1)(1-2a_j)W_{ij}\), select the linear terms in the
row products as in (11) there. Keep the chosen rows \(S\), the
union \(U\) of requested columns, and the original stationary trace
with baseline
\(\bar m_i=1-c_i+(2c_i-1)\sum_j W_{ij}a_j\).
Write \(m_j\) for the multiplicity of column \(j\) in one routing
of those requests, \(u_j=[m_j>0]\), and
\[
 d=n-|S|-|U|,\qquad \rho=|S|-|U|=\sum_j(m_j-u_j).
\]
The trace uses \(u_j\) just once, even if \(m_j>1\).
As before \(s_j+u_j\le1\) on nonzero terms and
\(\delta_j=1-s_j-u_j\). Equation (1) and the unmarked-defect
bound use only the stationary trace and remain valid.

**Theorem 3.** Assign rational weights \(w_j\) on columns and
pack only columns of equal weight together. Let
\(E=\sum_j |q_j-w_j-w_{\pi j}|\),
\(\lambda=\max(0,\max_j(w_j+1-q_j))\) and
\(\mu=\max(0,\max_j(-w_j))\).
Then every nonzero term satisfies
\[
                K\le E+2\lambda d+2\mu\rho .                  \tag{5}
\]
In particular with the elementary marked pairing weights 0 and 1
the bound is \(J+2d\) **without any cap on repetitions**. If
\(q=1\) identically, any packing works and \(K=d-\rho\) exactly.

**Proof.** By the physical matching of slots and constancy on
packets, \(\sum_j w_j m_j=\sum_i w_{\pi i}s_i\), regardless
of routing. Consequently
\[
 \sum_j (w_j+w_{\pi j})(1-2s_j)
   =2\sum_j w_j(\delta_j-(m_j-u_j)).
\]
Use (1) and charge the selected violations only to unmarked
defects. In the all-one case use \(w=1/2\) and no selected
violations. All these are support identities, independent of
the coefficient ring. \(\square\)

For the elementary certificate split each original pool in two
before packing. The conditional-expectation proof in Cycle pins
still applies. Each incidence belongs to one class fixed before
the seeds are chosen. In the sum-of-squared-deviations bound
each overlapping pair contributes to at most one class, while
rounding and the Cauchy-Schwarz sum over classes grow by at most
a constant factor. Loads and padding remain as in that lemma.
Any fixed finite list of weights works the same way.

For \(j_\tau\) stationary cycles the whole dense sum with
\(d\le H\) and (5) bounded above by \(B\) is accessible with
time exponent
\[
 O\left(j_\tau+(B+H+1)\log(2+n/(B+H+1))+L\log M\right) .       \tag{6}
\]
Specify \(d,\rho\) to determine the bound when necessary.
Choose one spin per cycle and the stationary comparison violations,
propagate the spins and check closure, then choose the defect
positions. This fixes \(U\) uniquely by \(u_j=1-s_j-\delta_j\).
Reject invalid descriptions and evaluate the trace and each
packet's union coefficient exactly. Each pair of masks occurs
once. For each packet one may multiply the row forms on the Boolean
cube and extract the coefficient of its prescribed union by
inclusion-exclusion on that union. This takes \(2^{O(L)}\) times
polynomial work, in polynomial space. All rows read the same
assignment. Equation (6) applies at every retained shift and
Taylor order, including the original working precision, by
polynomial arithmetic on the disc. It applies also to marked
row expansions preserving the physical packets.

## 5. Removing the repetition cost entirely

**Theorem 4.** For any signs and any real matching, the entire
dense contribution for \(|n-2|S||\le H\) when \(q=1\) everywhere
can be summed at time exponent
\[
 O\big(j_\tau+(H+1)\log(2+n/(H+1))+L\log M\big) .            \tag{7}
\]
There is no restriction on \(d\), on the number of times a column
is used, on the matching order, or on the packing. More generally
the same bound holds with \(H\) replaced by \(H+n-|D|\).
For \(q=1\), terms with \(|S|>n/2\) vanish.

**Proof.** In the all-one case \(K=d-\rho=n-2|S|\) independently
of the actual union. More directly, two consecutive selected
rows are incompatible, hence the number of 00 comparisons along
\(\tau\) is exactly \(n-2|S|\). In the mixed case two adjacent
ones require an unmarked head, so there are at most \(n-|D|\)
such pairs. The number of equal adjacencies is then at most
\(H+2(n-|D|)\). Enumerate \(S\) via these equalities and the cycle
starts. We still need to sum all possible unions without listing
their defects, which could be linear in \(n\).

For each selected row \(i\) pin \(X_i=a_i\), \(X_{\tau i}=b_i\).
Reject conflicts. The only free variables are at 00 adjacencies,
at most \(H+n-|D|\) in number. Enumerate their bits just once.
For each resulting assignment the contribution is
\[
  \prod_{i\in S}\left(-\sum_j K_{ij}[X_j\ne a_j]\right)
  \prod_{i\notin S}(1-D_i(X)\bar m_i).                        \tag{8}
\]
Actual signs, repeated columns and all shared parameters are
preserved. This costs only polynomial time per assignment.
At fixed \(S\), even the separate union sizes can be recovered
without enumeration of all masks. In each packet set
\(A=\{j:X_j\ne a_j\}\) on its columns and form
\[
 \sum_{B\subseteq A} z^{|B|}(1-z)^{|A|-|B|}
          \prod_{i\in S\cap P}\left(-\sum_{j\in B}K_{ij}\right).
\]
A routing with union \(U\subseteq A\) survives on \(B\supseteq U\);
its weights sum to \(z^{|U|}\). Multiply the packet polynomials
in one global marker, and restore the second product of (8).
The calculation uses \(2^L\) polynomial operations and polynomial
space per assignment. This proves (7), including separate \(d,\rho\).
\(\square\)

For the all-one case with \(n\) even and \(|S|=n/2\), each
stationary cycle has even length and an alternating phase.
A single even stationary cycle allows just two assignments,
whatever the matching. The following special case illustrates
why one should keep the shared-column sum. Take \(a_i=c_i=0\),
\(b_i=1\) on an even stationary cycle and a single dense packet.
Every selected row then contributes \(\sum_{j\notin S} W_{ij}\).
All unselected rows have \(D_i(X)=0\). The saturation layer equals
\[
          \sum_{S\ {\rm alternating}}
                    \prod_{i\in S}\sum_{j\notin S} W_{ij}.     \tag{9}
\]
There are \((n/2)^{n/2}\) potential routings per phase on dense
support. The unreduced terms with one column used throughout have
\(d=\rho=n/2-1\), yet (9) includes them. If many packets are
used, restrict each sum to that row's actual packet.

An even more general test ignores the matching order. Select rows
of the stationary path subject to their local compatibility, and
weight a word by the number of uncovered variables. On each
stationary cycle an ordinary two-state transfer with transition
from \(s_i\) to \(s_{\tau i}\) gives weight zero on an incompatible
11, a marker on 00, and one otherwise. A second marker counts
selected rows. Multiplying cycle traces gives an exact polynomial
count of possible words by coverage and size. Backtracking its
nonzero states enumerates the corresponding words with polynomial
delay. Thus a bound on this count, together with the actual number
of free variables, can replace the binomial estimate in (7).

## 6. Joint contraction of changes on the actual destination lists

**Theorem 5.** Set \(R=\log_2 M,\ M=6n\), and use the larger groups
and packet packing of [Cycle pins, Lemma 1](cycle-pins.md), with
the constant-size weight refinement of Section 4 if desired.
For each crossing ordered pair of groups \(A,B\), list the rows
in \(A\) whose matched columns are in \(B\), in stationary cycle
order. Cut every cycle at a public start. Treat different cycles
separately. Let \(p_*\) count nonempty lists. A public choice may
split them further. Local rows require no lists.

For each link of a list compare its two spins using the xor of
the preferred comparisons on the intervening stationary path.
Let \(V\) count failed list comparisons. Define \(l_e\) to be
the number of these paths that traverse the stationary edge \(e\).
Let \(\Lambda(b)\) be the sum of the \(b\) largest \(l_e\), capped
at \(n\). We have
\[
   V\le\min\{n,\sum_{e\text{ violated}} l_e\}\le\Lambda(K).   \tag{10}
\]
More precisely each list comparison is the parity of the violations
on that path. A physical violation can be visible on many lists.

For \(B_0\le n\), compute the dense contraction on \(V\le B_0\),
separately by \(K,d,\rho,|S|\), at every retained shift and every
Taylor order, in polynomial space and time exponent
\[
 O\left(
   \frac{n^{9/10}+p_*+(B_0+1)\log(2+n/(B_0+1))}
        {\sqrt{\log(2+n)}}\right).                             \tag{11}
\]
In particular the whole \(K\le b\) band is included with
\(B_0=\Lambda(b)\). Choosing one list per **contiguous** crossing
run gives \(V\le K\), and charges at most one bit per run plus
the coded exceptions. Long interleaved lists with low \(V\) use the
same bound even if \(K\) is large. The two budgets serve different
geometries.

**Proof.** Guess and check the physical variable bit and selection
spin on each stationary edge crossing a group boundary, at cost
\(O(n^{17/25})\) in the exponent. Keep other stationary indices
inside their groups. Each source can evaluate both its own list
comparisons and all stationary violations it owns.

Send the first spin per list. For each ordered pair, pool all
comparison positions across its lists. Send just the subset of
failed positions. The decoder propagates the XOR relations and
their specified exceptions. Neither direction needs to know spins
in the gaps. Guess the number of failures in each ordered pair,
using \(O(n^{2/5}\log n)\) bits total. For sizes \(m_e\) and counts
\(v_e\), the codes have length
\[
  p_*+\sum_e\lceil\log_2\binom{m_e}{v_e}\rceil
   \le p_*+O(n^{2/5})+\log_2\binom n{\sum_e v_e}.
\]
Use zero for invalid codes. All decoded selections are checked by
their owner. Their target group has every real column of its
packets, so it evaluates (8) on its local assignment and the
received selection masks. Specifically the second product in (8)
and the pin tests stay with the row owner, the linear products
move to the column owner. Use the packet marker of Theorem 4 if
union sizes are required. A local row needs no transfer. Each
physical assignment is summed once within its group. Every valid
spin word gives exactly one set of codes.

Each group touches \(O(n^{4/5})\) bits by the real load bound on
both ends, and entry evaluation takes exponent \(O(n^{4/5}+L\log M)\).
Guess marker subtotals and digits as in [Joint contraction](joint-contraction.md).
Apply the Boolean solver at scale a sufficiently large multiple
of \(n^{9/10}\) plus the total bits. Its allowed degree dominates
\(n^{4/5}\), since \(0.9^2>0.8\). This gives (11).
\(\square\)

One can optimize the **worst-case linear charge** of this method.
Start with the unsplit lists. Every gap may either be communicated
by a fresh spin or left for parity coding. For a positive integer
cost \(c\), minimize
\[
   \#\{\text{extra starts}\}+c\sum_{\text{largest }b}
                         \text{remaining loads}.              \tag{12}
\]
The loads are uncapped. This is an exact polynomial-time problem.
For a nonnegative integral vector of loads the sum of the largest
\(b\) entries is the minimum over integers \(t=0,\ldots,n\) of
\(bt+\sum_e(l_e-t)_+\), by taking a threshold at the order
statistic. Concatenate the opened cycles in public order, so every
gap is an interval. For each \(t\) maximize
\(\sum_I x_I-c\sum_e y_e\) subject to
\[
  \sum_{I\ni e}x_I-y_e\le t,\quad 0\le x_I\le1,\quad 0\le y_e\le n.
\]
Here \(x_I=1\) retains a gap. For integral choices and \(c\ge1\)
one can also insist on \(y=0\): drop one interval at an overloaded
edge. The loss of one retained gap is offset by decreasing the
overload penalty by at least one. Every square minor of the interval
incidence matrix is \(0,1,-1\). In an ordered square submatrix
subtract the preceding row from each row from bottom to top.
Every column now has at most one \(+1\) and one \(-1\).
Expand along any singleton or zero column, or use the zero row
sum across rows if every column has both signs. Appending signed
unit rows or columns preserves this property. Hence an integral
optimum exists by Cramer's rule and can be found by rational linear
optimization with successive tie breaking. Add the number of
original gaps and \(cbt\), subtract the optimum, and take the
least value over \(t\). This proves (12). With \(c\) on the order
of \(\log(2+n/b)\) it gives a sufficient budget for (11). It does
not assume that the sum of the worst-case loads is tight.

There is a useful dual interpretation. The optimum in (12) equals
the largest number of original gaps hit by at most \(cb\) stationary
edges. In fact write \(D_{eI}=[e\in I]\). After dropping overloads
the minimum is
\[
 \min\{\mathbf1^Tr+cbt: Dr+t\mathbf1\ge D\mathbf1,\ 
                              0\le r\le1,\ t\ge0\}.
\]
The new column of ones is a full interval, so this relaxation is
integral. Its linear programming dual maximizes
\((D\mathbf1)^Ty-\sum_I z_I\) with
\(D^Ty-z\le\mathbf1,\ \sum_e y_e\le cb,\ y,z\ge0\).
The same minor argument transposed gives integral solutions.
With \(z_I=(\sum_{e\in I}y_e-1)_+\) this counts intervals hit,
and repetitions of points never improve the objective.

## 7. A simultaneous exclusion test with random stationary signs

Fix both permutations and arbitrary \(a,c\) before choosing independent
fair \(b_i\). Let \(j_\pi\) count the matching permutation cycles.
At zero the probability of **any** nonzero summand in \(0\le d\le h\)
is at most
\[
 2^{j_\pi}\sum_{0\le d\le h,\ n-d\ {\rm even}}
          \binom nd 2^{-\max(0,(n-3d)/2)}.                  \tag{13}
\]
The \(d\) matching 00 positions and the cycle starts specify the
whole spin word. For a fixed such word at least \(|S|-d\) selected
rows have nondefect stationary heads. Their required comparisons
fix distinct independent marks. Sum over words, without treating
their survival events as independent. If \(j_\pi\le n/4\) and
\(h=\lfloor n/64\rfloor\), the bound is at most \(2^{-13n/128}\),
using \(\sum_{d\le n/64}\binom nd\le (64e)^{n/64}<2^{n/8}\).

The signs and the cycle count both matter. Take \(m\ge2\) pairs,
let \(\tau\) interchange the two sites of each pair, and let
\(\pi\) exchange the second site of each pair with the first of
the next, cyclically. Use \(a=c=0,\ b=1\). At saturation every
matching pair and every stationary pair alternates. Their union
is connected, so precisely two words survive. Both have all bits
fixed, unselected factors one and selected slopes positive one.
The degree \(n/2\) coefficient is exactly two.

Even random signs can leave saturation with high probability on
a different wiring. Use \(m\ge3\) matching transpositions and send
both sites by \(\tau\) to the corresponding sites of the next
pair. At saturation the selected site in each pair specifies
the selected site of the next by its required comparison. Each
of the \(m\) maps is an independent uniform function from two
points to two points. If any is constant, their cyclic product
has exactly one fixed point. Otherwise the product is a fair
permutation. All such compatible words have unique physical
assignments and nonzero signed weights at zero. Thus the probability
of at least one is \(1-2^{-m-1}\), and that of a unique word
is \(1-2^{-m}\). A unique word also guarantees a nonzero summed
coefficient for every \(a,c\).

## 8. Linear duplication on surviving terms

Let \(g\ge5\) be odd, with \(g\) groups each carrying one stationary
cycle of \(m\) consecutive segments of length \(2g\). In applications
take \(m=g^3\), so \(n=2g^2m\), and the group counts and loads meet
Section 6. Use the elementary batches inside each group as there.
Index sites by \((A,t,h,j)\) for group, segment, half and offset
\(0\le j<g\). For \(j<g-1\) set
\[
 \pi(A,t,h,j)=(A+j-1\bmod g,t,h,j\mathbin{\oplus}1).
\]
At \(j=g-1\) keep the shifted destination \(A+j-1\), preserve
\(t,j\) and reverse \(h\). This is bijective. The only local
offset \(j=1\) goes to its predecessor, so all clauses are simple.
Use \(a=c=0,\ b=1\).

In each segment of each group allow either of the two words

* \(P\) uses \(s=j\bmod2\) in both halves.
* \(Q\) uses this in half zero and its complement in half one.

Every occurrence of \(P\) gives two 00 stationary comparisons,
and \(Q\) gives none, including the link to the next segment.
At zero **exactly the synchronized choices** contribute. Indeed, at
offset three of half one a \(P\) in group \(A\) requires offset two
of group \(A+2\) to be unselected. It therefore forces \(P\) there
and hence all the way around the odd group cycle. Conversely for
synchronized choices every selected row reads an unselected site,
including at the reversed last offset. Each \(P\) leaves two sites
uncovered, the start of its second half and the start of the
**next** segment, both read by the local selected row at offset
one of the corresponding half. All sites are forced to \(X=1-s\),
which satisfies all pins and gives weight one. Thus with \(p\)
synchronized \(P\) segments the restricted coefficient is
\(\binom mp\) at \(K=d=2gp\). Every summand in the unrestricted
expansion at zero is nonnegative for these signs.

Each crossing ordered pair sees exactly one offset twice per segment.
Successive sites on its list are an odd distance \(g\) apart. Each
within-segment comparison fails precisely on \(P\), as does the
next link if present. Consequently
\[
 V=g(g-1)(2p-[\text{last is }P]).
\]
At \(p=\lfloor m/2\rfloor\) the fraction of failed comparisons on
**each** list approaches one half, although \(K/n=O(1/g)\). Even
after any fixed public splitting, if each ordered pair must recover
its own word from its message alone and public data, every such
fixed-length code needs at least \(\log_2\binom mp\) bits per pair.
The second-half spin at a single offset identifies that segment's
choice. This costs \(\Omega(n)\) in total. A common description
needs just \(m\) bits. This comparison concerns independent decoding
of masks. It is not a lower bound for scalar algorithms.

At an arbitrary dense shift one must restore the unsynchronized
choices. There are \(gm\) local choices and at most \(2gm\)
uncovered physical bits. Equation (8) therefore computes this
restricted sum in \(2^{3gm}\operatorname{poly}(M)\) time, including
Taylor arithmetic. It is unnecessary to transmit all list words.
The restriction specifies a subfamily of masks in a layer.
Theorem 4 also computes the entire band \(0\le n-2|S|\le2gm\)
on these inputs in exponent \(O(g+gm\log g+L\log M)\).

## 9. Mixing two segments restores the missing choices

Take one packet per ordered pair including local pairs, with both
halves of \(m\) segments on its \(2m\le L\) real slots. Consider the
restricted masks of Section 8. All free bits are at first offsets
of halves immediately following a half of \(P\). Each has a pinned predecessor one and a pinned
successor zero, so every baseline factor is one. Sum its two
values only in the packet reading it. This factorization is valid
for a run of consecutive segments even if the next segment belongs
to another packet block, since the next first spin always vanishes.

At a real \(T>L\) with \(L\) even all entries of the original
Cauchy polynomial have the same strict negative sign. The denominator
has \(L-1\) negative factors and every numerator factor is positive.
Hence a word survives over the rationals iff every packet with a
selected row has at least one column not pinned to zero. This
criterion allows any number of repeats. With oriented pair packets
as above, the exact test is
\[
   \text{all groups use only } P,\qquad\text{or}\qquad
   \text{each group has at least one } Q.                     \tag{14}
\]
Indeed at odd offset three each group has a selected row in
the first half, and its target offset two in the first half
always supplies a one. The relevant obstruction is instead at
**even offset two**. A source using any \(Q\) selects a second-half
row there. The destination at offset three has only pinned zeros
unless it too uses some \(Q\). This propagates by shift one.
Conversely at positive even offsets below the last, a destination
\(Q\) supplies a one at the odd target in its second half. At
odd offsets the first half of an even target supplies a one
or a free bit, which can be set to one. At the reversed last
offset the first half of the target is always pinned one.
With only \(P\) no even row is selected. This proves (14).

The number of surviving words is \(1+(2^m-1)^g\), compared to
\(2^m\) at zero. At fixed total number of \(P\)'s, all surviving
words have the same sign since \(|S|=g^2m-\#P\). In particular
mixing two segments restores \(2^g-2\) unsynchronized words with
exactly one \(P\) per group, each at the same degree. This
argument uses real signs only to certify nonzero polynomials.
The finite modular computation below checks the actual residue
separately. If the rank of a crossing message is assessed with
arbitrary masks, dropping the restored terms at a single dense
point is unsafe. A restriction defined before interpolation and
known to contribute zero at the target may still be discarded
across the **entire** interpolation.

## 10. All orders by a legal packing on this geometry

**Theorem 6.** For the permutations of Section 8, arbitrary signs,
\(m=g^3\) and the parameters of Cycle pins, the full dense scalar
at every shift, with all Taylor orders, is computable with a
common legal packing in polynomial space and time
\[
                      2^{O(gL\log n)}\operatorname{poly}(M).
                                                               \tag{15}
\]
No layer or synchronization assumption is used. One can also vary
the destination permutation on groups separately at each offset
and half, preserving simplicity and using the same group permutation
throughout a packet of segments. The offset and half maps stay fixed.

**Proof.** Use blocks of \(L/2\) consecutive segments, padding only
the final block. Inside a block, for each group and offset pack the
two halves together for all segments. For the variant with different
destinations in different halves use one packet per half instead,
or use blocks of \(L\) segments and pack each half separately.
Every slot records its real column via \(\pi\). Give all sites in
a block a common full word. The labels are diagonal so every
slot is legal, and each packet has a single ordered pair of groups.
Use least-loaded assignment of the blocks over \(r^a\) full words.
The block size on either side is \(O(g^2L)\), so the padded symbol
load is at most
\[
 (n+O(g^2L))/r+O(r^{a-1}g^2L)=(n+o(n))/r
\]
by \(r^a\le M^{1/32}\) and \(L=M^{o(1)}\). The number of stationary
links between different blocks is at most \(g\lceil 2m/L\rceil\).
They enter the following transfer directly. We use the diagonal
packet and load conditions, not the supplementary small total
cut count of Cycle pins, Lemma 1.

For each block, fix a bit per group entering and leaving it.
Within the block expose the start of each half (including those
already given), at most \(2gL\) bits. The successor of every last
offset is now known. Process offsets in pairs \(0,1\), then
\(2,3\), and so on, followed by the final offset. Each packet
reads exclusively from the same pair, or from the final offset
itself. For a pair enumerate its physical variables across the
block and the next offset's physical variables, at most \(6gL\)
bits. Check fixed bits, evaluate the actual affine clause products
and sum, passing forward exactly the next offset's variables.
For the last offset use the exposed successors. This is ordinary
matrix composition with the bits of one offset as the index.
Sum over the exposed internal starts. Compose the block matrices
and take the trace. This retains every real variable once, including
all repeated uses of that variable inside a packet.

For polynomial space, inside a block compute a single entry by
binary recursion on the pairs of offsets, enumerating the midpoint
index on each call. This generic implementation costs
\(2^{O(gL\log g)}\) time in polynomial space. Compose the blocks
by the same recursion at index length \(g\), with an additional
factor \(2^{O(g\log m)}\). Retain the common Taylor variable
throughout. This proves (15). With exponential space, sequential
composition removes the logarithm. At zero use a single segment
per block and the undeformed matching to obtain exponent
\(O(g\log n)\) in polynomial space. \(\square\)

The savings in (15) exploit physical geometry. In particular
the matrix order on the offsets is unrelated to the previous
independent list descriptions. The graph has small cuts along
the segment index. The proof does not impose this order on a
general cubic instance.


## 11. Verification

These notes give mathematical arguments and finite checks outside
Lean. Run the following in the research directory with assertions.

~~~powershell
python -B experiments/signed_balance.py
python -B experiments/destination_lists.py
python -B experiments/offset_contraction.py
~~~

* [Signed balance](../experiments/signed_balance.py) checks 571520
  word tests for 578 wirings, 36 direct dense or zero comparisons,
  and a saturation example with every repeat count from zero through
  three present. See [results](../results/signed_balance.json).
* [Destination lists](../experiments/destination_lists.py) compares
  10240 primal and dual interval values on four edges. It enumerates
  the random transposition model for three through seven pairs,
  and 50176 restricted words on three simple cubic wirings at zero.
  On the first two dense block sizes with \(g=5,L=8,T=17\), the
  surviving counts modulo \(2^{112}\) are 2 and 33 respectively.
  The latter include 30 unsynchronized words, whose summed residue
  is 2582940305389510904758479139897344. The two-segment case checks
  all 1024 words by packet products and 88 by direct free-bit sums,
  including all 32 choices with one \(P\) per group. See
  [results](../results/destination_lists.json).
* [Offset contraction](../experiments/offset_contraction.py) uses
  \(g=3,m=1\) for small full enumeration. The transfer of Section 10
  still works with three offsets. Section 8's offset-three argument
  uses \(g\ge5\). Six cases cover two sign patterns and three
  specializations. The direct method enumerates all \(2^{18}\)
  words per case. See [results](../results/offset_contraction.json).
  None of the finite checks estimates the asymptotic Boolean runtime.
