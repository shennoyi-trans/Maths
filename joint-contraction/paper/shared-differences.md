# Putting both ends back into the Cauchy sum

We continue [coupled shifts](coupled-shifts.md) and use the
[source kernel](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
The aim is to measure exactly what cancels when one uses a shared
column bit, then sums the actual signed clauses and equalities.
All claims here are mathematical arguments outside the Lean library.

## 1. The joint polynomial

Take a cubic formula with \(n\) variables and \(n\) clauses, three
distinct variables per clause, and arbitrary fixed signs. Use one
Boolean column bit \(X_e\) per occurrence, shared by the two
subdivision ports. There are \(m=3n\) such bits and \(M=6n\)
real slots. For one packet of length \(L=2^a,\ a=2u\), use
\(T=t+2L,\ -L\le t<L,\ i=v_2(t)<u\), \(D=L/2^i\) and
\(A=\mathcal C(T)/\mathcal C'(0)\), of valuation \(a+1\).
Entries between packets are zero. Put
\[
 C_{xe}=\sum_{y\text{ of }e} W_{xy},\qquad
 W_{xy}=\frac A{T+x-y}\quad\text{within a packet}.
\]
Both terms in a column are present, including if both ends are
in the same packet. For a row let \(f_x=(CX)_x\). Introduce one
additive variable \(h_x\) on each such form. Write \(l_0(f)=1-f\)
and \(l_1(f)=f\). A clause forbidding the output triple \(b\)
and a variable owner respectively have the exact summed factors
\[
 F_b(f)=1-\prod_{j=1}^3 l_{b_j}(f_j),\qquad
 G(f)=1-\sum_j f_j+\sum_{j<k} f_j f_k .
\]
The cubic terms in the two products of the equality cancel.
Define the multilinear polynomial
\[
 Z(h)=\sum_{X\in\{0,1\}^m}\prod_v F_v((CX+h)_v),
 \qquad F_v\in\{F_b,G\}.
                                                               \tag{1}
\]
All factors use the same \(T\) and the same \(X\). The constant
coefficient is the required unmarked scalar at this evaluation.
The other coefficients are simultaneous differences in the row
arguments, not sign assignments. The mixed difference in a set
of positions is just coefficient extraction at those positions.

## 2. What survives identification of columns?

All determinants below are taken on two-local lifts. A matrix
modulo \(2^P\) has intermediate dimension at most \(d\) if it is
the product of two matrices through \(d\) indices over that ring.

**Lemma 1 (two poles).** Let \(W_{I,J}\) be a nonsingular
\(s\)-row square minor in one packet with determinant valuation
\(w\). Let \(E\) be the owners of the selected columns. Then the
actual matrix \(C_{I,E}\) has a minor of size at least
\(\lceil(s-1)/2\rceil\) and valuation at most
\(w+(a-1)s\). No requirement that the selected owners be
different or that their mates be elsewhere is needed.

**Proof.** Write \(R_x=T+x\). If an owner \(e\) of slot \(y\)
has mate \(y'\) in this packet, then
\[
   (y-y')W_{xy}=(R_x-y')C_{xe}-2A.                         \tag{2}
\]
This is the partial fraction identity obtained by cancelling
the two denominators separately. A lone slot needs no multiplier.
Multiply each selected column by its own multiplier and expand
the resulting determinant multilinearly. Each column is now
an integral combination of columns of \(C_{I,E}\), columns of
\({\rm diag}(R_x)C_{I,E}\), and the all-ones vector. At most
one constant column can occur in a nonzero term. Expand by
these three classes along disjoint sets of rows. Every term
is an integral multiple of a product of two actual minors,
with the diagonal multipliers factored out on their rows.
The two sizes sum to at least \(s-1\). The determinant on the
left has valuation at most \(w+(a-1)s\), so some product
has valuation at most this much. Both minors in that product
obey the same bound by integrality. Use the larger one.
\(\square\)

**Remark.** The additive one in this proof is the displacement
rank of a Cauchy matrix. There is no division by a difference
of two even addresses in (2).

**Lemma 2 (across packets).** Suppose a cut has a square
crossing minor of the unmerged \(W\) of size \(s\) and
valuation \(w\), rows in groups on one shore and columns in
groups on the other. If there are \(b\) packets, the same cut
has an actual \(C\) minor of size
\[
           j\ge (s-b)/8,\qquad v_2(\det C_0)\le w+as .
                                                               \tag{3}
\]

**Proof.** The nonzero determinant splits into square packet
blocks. Apply Lemma 1 to each and take the indicated minors.
Their total size is at least \((s-b)/2\). Independently mark
each packet with probability one half. In a marked packet keep
the columns with both ends in it or with the other end outside
the marked packets. In expectation at least one quarter of the
total selected size survives. Use a marking attaining this.
For any subset of columns in a nonsingular integral minor,
Laplace expansion supplies the same number of rows with minor
valuation at most the original valuation. Apply this in each
marked packet. Now all kept owners are distinct across packets
and the actual submatrix is block diagonal. The determinant
valuations add. \(\square\)

## 3. Summing the SAT tensors at fixed signs

For the moment add a unary marker on a selected set \(J\) of
source columns, by inserting \(\prod_{e\in J}(1+z_eX_e)\) in
(1). Call this polynomial \(Z_J(h,z)\). Put the \(z_e\)'s at
their owners. Use the coefficient tensor of this polynomial with
axes grouped by the prescribed partition. Switching each argument
to values 0 and 1 instead is an invertible integral map.

**Theorem 3.** Suppose there is a crossing minor of the actual
matrix \(C\) of size \(j\) and valuation \(w'\). Some subset of
its columns of size \(d\ge j/3\) serves as \(J\) such that the
coefficient tensor of \(Z_J\) has intermediate dimension at least
\(2^{d/32}\) across that cut whenever
\[
                         P>w'+m+2d.                         \tag{4}
\]
The signs can be chosen arbitrarily and never have to vary.
All nonconstant row markers on the source side can be projected
to a single fixed coefficient. In this statement the two shores
are the side containing the selected rows and the opposite side
containing the selected columns.

**Proof.** Choose one selected row per represented owner.
Use Laplace expansion again to choose \(d\) source columns
with determinant valuation at most \(w'\). At an unused clause
the third mixed difference is a unit. At a variable any second
mixed difference is one. Thus a fixed coefficient gives one
up to sign at every unused owner. At a used clause the two
differences away from the selected position give its single
literal factor up to sign. At a used variable the three
first differences are \(D_i=-1+f_j+f_k\), for distinct \(i,j,k\).
Hence \(1+D_j+D_k-D_i=2f_i\). At each selected owner we
can consequently produce either 2 or \(2f_i\) by integral
linear combinations of coefficient rows.

The source markers yield every product of the selected bits,
and by inclusion-exclusion every indicator of a specified
assignment \(x\) to \(J\). Thus we obtain the matrix
\[
 T_{S,x}=2^d\sum_{Y\in\{0,1\}^{m-d}}
               \prod_{j\in S} (g_j(x)+b_j(Y)),
 \quad g=C_{I,J}x,\quad b=C_{I,J^c}Y .
                                                               \tag{5}
\]
Neither the two physical uses of a bit nor the occurrences in
different rows are decoupled here.

To undo the sum over \(Y\), use the commutative algebra with
variables \(v_j^2=0\). Products \(\prod(1+v_j f_j)\) multiply
by addition of their arguments. Let
\[
 D(v)=2^{-(m-d)}\sum_Y\prod_j(1+v_j b_j(Y)).
\]
After replacing \(v\) by \(2v\) this has integral coefficients:
each degree-\(k\) monomial of the forms uses at most \(k\)
distinct Boolean bits, even if several of them are shared.
Its constant coefficient is one, so \(D(2v)^{-1}\) is integral.
Consequently \(2^d D(v)^{-1}\) is integral as well. All averages
here define identities on rational lifts. Apply the resulting
integral convolution to the rows of (5) before reduction. The
result is \(2^{m+d}(\prod_{j\in S} g_j(x))_{S,x}\).
By [shift window, Theorem 10](shift-window.md) the latter
unscaled matrix has dimension at least \(2^{d/32}\) at
precision \(P-m-d>w'\). Scaling by \(2^{m+d}\) preserves
that bound at precision \(P\), by Smith reduction as in that
note's Theorem 11. This proves even a slightly smaller loss
than (4). \(\square\)

**Corollary 4.** In the random cubic graph model of
[coupled shifts, Theorems 7 and 9](coupled-shifts.md), at the
same valuations, shifts and load limits, the marked contraction
at precision \(P\ge MD/u\) requires at least
\(2^{\Omega(M)}\) and \(2^{\Omega(M/u^{2/5})}\) respectively
across some group cut. One may put markers on all column owners
in advance and project unneeded ones to degree zero.

Indeed use \(k=\lceil\log u\rceil\) and the aligned matching
fraction \(\epsilon\) of that note. Retain a black-to-white cut
of at least \(\epsilon M/4\) matching edges and then exactly
\(\lfloor\epsilon M/8\rfloor\) of them. As in
[shift window, Theorem 4](shift-window.md), the determinant
on these rows and columns has valuation at most
\(s(a+1+D/2^k)\) for size \(s\): cross-residue valuations
cancel and within one residue the sum of the valuations of
differences of the reduced indices from any fixed one is
at most \(D/2^k\) on each side, counting unordered pairs
only once. Thus \(w\le P/4\) for large \(u\). There are at
most \(cM/L=o(s)\) packets, and \(as+m+2s=o(P)\).
Lemmas 1 and 2 and Theorem 3 apply. The conclusion covers
arbitrary same-packet mates as well as distant ones.

The proof deliberately uses different coefficients on many
owners. It does not give a lower bound for the single scalar
\(Z(0)\). In particular the high mixed differences used to
remove unwanted factors need not occur in a prescribed low
Taylor order.

## 4. Reading out shared bits without column markers

First consider a cut across which \(q\) distinct column owners
have one ordinary shifted reader on each side. The slot \(y\)
has an ordinary reader if \(y-t\) is a real row in that packet.
Greedily take a matching of size \(d\ge q/5\) in the multigraph
of these readers on row owners, of maximum degree three.
The coefficient table of (1) has intermediate dimension at
least \(2^d\) at \(P>m\). Indeed use the row differences of
Theorem 3 on each shore to produce either \(1\) or
\(2f_j-\sum_e C_{je}\) at each selected owner. For a variable
one produces the constant 1 separately by a second difference.
The second choice is the corresponding linear form in independent
uniform signs \(2X_e-1\). Their normalized product averages
are integral since a monomial has mean zero or one. Modulo two
only the shifted slot survives at each selected row. Thus the
matrix after dividing by \(2^m\) is the identity modulo two,
indexed by matched subsets. This proves the claim by Smith
reduction. This test is silent when all ordinary reads are local.

Here is a second test specifically for local ordinary reads.

**Lemma 5 (two-sided elimination).** Select \(d\) clause rows
on the left and \(j\) variable rows on the right, with at most
one selected row per owner. Suppose the two lists of forms
depend on common bits \(X\) of length \(j\), with all other
bits private to one list or unused. Write the two lists as
\(UX+b(Y)\) and \(VX+c(Y')\). Suppose \(V\) is an integral
matrix invertible modulo two and some \(d\)-square minor of
\(U\) has valuation \(w\). Then at \(P>w+m+d+2j\) the
coefficient tensor of (1), with **no** column markers, has
intermediate dimension at least \(2^{d/32}\) across this cut.

Indeed select products as in Theorem 3, at cost \(2^j\) on
the variable shore and no scaling on the clause shore. Private
averages on the two sides are now independent. Apply their
inverse convolutions as in (5), at scaling costs \(2^d,2^j\),
respectively. The resulting table is
\[
    2^{m+d+j} B(U) B(V)^{\mathsf T},\qquad
    B(Q)_{S,x}=\prod_{i\in S}(Qx)_i .
                                                               \tag{6}
\]
The right factor is invertible modulo two: in characteristic
two the invertible binary map \(x\mapsto Vx\) permutes the
Boolean cube, and monomial evaluation there is triangular.
Invert it before setting the excess common bits to zero.
Apply the squarefree bound as in Theorem 3. \(\square\)

## 5. A simultaneous construction

**Theorem 6.** Let \(r=2^u,\ L=2^{2u},\ F=r^{2u}\).
There is a fully occupied, exactly uniform legal packing of
a connected simple cubic formula with \(\log M=64u^2+O(u)\).
For every fixed signing, every \(0<|t|\le L/4\) with
\(i=v_2(t)<u\), and every cut of the \(r\) groups of coordinate
\(i\) with both sides of size at least \(r/3\), the coefficient
tensor of (1) at \(T=t+2L\), \(P=\Theta(MD/u)\), \(P\ge MD/u\),
has intermediate dimension
\[
                     2^{\Theta(M/\sqrt u)}.                   \tag{7}
\]
Ordinary shifted reads are local everywhere. All column bits,
including those without a shifted reader, have been summed.
Only row differences remain. This includes all orders of the
groups via their balanced prefixes.

**Inventory.** Use \(n=2L F^3 K\), \(K=2^{58u^2}\). For each
of three colours make \(n/L\) clause packets and as many
variable packets. Names are \((A,B,C,h,s)\) with three full
words, a repetition \(1\le h\le K\) and a bit \(s\).
Use initial ordered label pair \((A,B)\) in each, exchanging
its symbols on the set bits of the address. At a fixed slot
\(y\) pair each clause packet to a variable packet in the
same colour and slot with the same repetition. The variable
packet's three words, in each coordinate separately, are
\[
 (C,B,A)\text{ if the slot bit is zero},\qquad
 (A,C,B)\text{ if it is one}.
\]
Keep \(s\) on the middle interval \([L/4,3L/4)\) and flip it
otherwise. This is a permutation. The two column labels agree,
and the triple of actual clause, column and variable labels
is \((A,B,C)\) or \((B,A,C)\) coordinatewise. Hence all triples
are uniform at every address, every ordered pair of row and
column labels appears \(M/F^2\) times, and every symbol has
load \(M/r\) on each side at each coordinate.

Make \(n/F\) owners per label on each shore.
Each owner gets one slot of each colour. To do
this with a spanning cycle, direct colours one and two
oppositely on the two sets of \(F\) row labels. Their arcs
form a connected balanced digraph by triple uniformity.
Follow an Euler tour, using a fresh owner at each visit.
This makes a simple alternating cycle on the \(2n\) owners.
Assign colour zero to clause owners arbitrarily within each
label. For each variable label match the incoming colour-zero
arcs to its owners, excluding the two neighbours already used
at their clause. At most two entries per row and per column
are forbidden, so Hall's condition holds for \(n/F\ge4\):
sets of at most half the size have enough neighbours by
minimum degree and larger sets see every vertex. This proves
simplicity and connectivity without changing the packet
permutations. In particular, within colour zero no two rows
on either shore have a common owner.

**Choice after seeing the shift and cut.** In colour zero
select clause packets with bit \(s=0\), letter \(A_i\) on the
left and \(B_i,C_i\) on the right. There are at least
\(n/(54L)\) such packets. Select on the variable side all
packets of colour zero with bit zero and the first two letters
at coordinate \(i\) on the right. Every row of these packets
is on the right. The common bits of the two packet lists are
*exactly* the middle slots of selected clause packets with
bit \(i\) zero. Indeed the outer slots flip the extra bit,
and slot bit one would put \(A_i\) in the first variable
letter. For every common bit at slot \(y\) take the variable
row \(y-t\) in its actual mate packet. These are distinct
in-range rows, their matrix \(V\) is the identity modulo two
in the corresponding order, and their remaining inputs
cannot be other inputs to the selected clause packets.

**Cost of the left minor.** Put \(H=2^{i+1},\ s_0=L/(2H)\)
and \(l=\lfloor s_0/(4\sqrt u)\rfloor\). For each residue
\(z\bmod H\) with bit \(i\) zero, take the first \(l\) slots
of this residue in the middle interval as columns. Take the
first \(l\) rows of the residue \(z-t+2^i\bmod H\) in that
interval. This residue also has bit \(i\) zero, so the rows
are on the left. Each residue has exactly \(s_0\) available
slots. Different pairs have distinct residues modulo \(2^i\)
on the column side and the corresponding translates on the
row side. Within each pair the denominator valuation is \(i\).
The Cauchy determinant calculation in
[shift window, Lemma 2](shift-window.md) therefore costs
at most \(l(a+1)+2l^2\) per pair. Here the aligned residues
are taken modulo \(2^i\), with the **opposite** lift chosen
to force a crossing. For all selected packets the size is
\(d\ge n 2^i l/(54L)=\Omega(M/\sqrt u)\), and
\[
 w\le d(a+1+2l)\le n(a+1+D/(8\sqrt u))/(16\sqrt u).
\]
Since \(D\ge2^u\), the working precision \(MD/u\) easily
covers \(w+m+d+2j\). Lemma 5 gives the lower bound. For the
upper bound apply [joint contraction](joint-contraction.md):
each \(h_x\) stays at the row group, and the original
crossing weight test and \(O(M/\sqrt u)\) bit count are
unchanged coefficientwise. Each global word contributes one
product of group polynomials. The profile cost
\(O(r^2\log M)\) is absorbed. \(\square\)

**A distinction about access to this table.** At each fixed
clause its eight difference coefficients span exactly the
same module as all sign choices. Indeed the highest difference
is a unit, and the other differences give all products of
subsets of its literal factors after subtracting the constant
where necessary. For the equality the cubic difference is
zero, and the three first differences have determinant two
on linear terms. The proof uses only one variable row per
owner and pays for that factor two. There is no requirement
to compute the table when only the constant term is needed.

## 6. A scalar algorithm with dense crossing choices

We now set **all** the \(h_x\)'s to zero. This section uses a
different packing, chosen for an arbitrary given cubic formula.
Use \(R=\log M,\ u=\lfloor\sqrt{R/64}\rfloor,\ r=2^u,\ a=2u\).
For the whole disc \(T=t+2Lz\), split the actual row forms as
\(U_x+cV_x\) by the local/crossing convention in
[dense common Cauchy, (1)](dense-common-cauchy.md). Here \(c\)
counts crossing uses and \(z\) is the single common Taylor
variable. The \(V\)'s can carry Newton weight variables as
in that note. We use the unmarked sum at \(c=1\) only after
extracting the desired layers. The crossing count is distinct
from both Taylor order and Newton weight.

**Theorem 7.** For every simple cubic bipartite SAT input and
arbitrary signs one can choose a single legal packing such that
at every retained node, to the full prescribed precision, the
following parts of the scalar have polynomial-space algorithms
of time exponent \(O(M/R^{11/20})\):

1. Every crossing count from \(5n-h\) through \(5n\),
   with \(h=\lfloor M/(R^{3/10}\log R)\rfloor\), at **all**
   Taylor orders. Counts above \(5n\) vanish identically.
2. More generally fix per variable degree 0, one specified
   linear summand of (8), or the entire degree 2 term.
   Fix per clause any one crossing subset (including empty).
   Sum all expansions with at
   most \(h\) owners deviating from these choices. This works
   for any one such prescription and for disjoint unions of
   \(2^{O(M/R^{11/20})}\) such neighbourhoods with centres
   enumerable within the stated resources.
3. All Taylor orders through
   \(\lfloor M/(R^{1/20}\log R)\rfloor\) at every crossing
   count, as in [shift packing](shift-packing.md).

Parts 1 and 2 also permit any specified Newton weight profile.
The algorithm can sum over all of them directly. One may
track the crossing count in part 2 to avoid counting an
overlap with part 1. No estimate of coverage by a small
number of prescriptions is assumed.

**Packing.** Sample one independent full word for each row
owner and one further independent word per original variable.
Use the latter as the label on **all three** of its distinct
Eq2 columns. This identifies no bits. Write \(D_0=r^{2a}\).
Each label pair is uniform. For total squared deviation of
the pair loads from \(M/D_0\) the expectation is at most
\(9M\): each incidence shares a row or a column seed with
at most \(3+6\) incidences including itself. Fix seeds by
conditional expectation, using the pair-of-incidences
expansion as in the source. The load maximum is at most
\(M/D_0+3\sqrt M\). In fact the total deviation can also
be bounded by \(6M\) for large \(u\). In each six-incidence
column seed class the three variable incidences have the
same row, and the three clause incidences have different
rows. The ordered pairs sharing both seeds number
\(12n=2M\), while a pair sharing just one contributes at
most \(1/r^a\). This gives \(2M+9M/r^a\) in expectation.

Pad to height \(L\lfloor 3M/(LD_0)\rfloor\) per label
pair and use the source slot rule. This meets all three
packing bounds. Independently shuffle within each pair class
as in [shift packing, Section 1](shift-packing.md).
There the conditional real density is still at most \(7/20\)
after \(O(\log M)\) exposures. The stopped exploration uses
only the actual owner degrees (three and two), never the
number of copies of a **label**. Hence its deterministic
construction gives part 3 at cost \(2^{O(R^2)}\) for packing.
For parts 1 and 2 any of the shuffles works.

**The joint local calculation.** At coordinate \(i\) let \(g\)
be a variable row label and \(b\) its common column label.
All \(U_j\)'s of this variable live at \(g\) and all \(V_j\)'s
at \(b\), including their weight indices. If \(g=b\), define
them with \(V_j=0\). The expansion of its equality is exactly
\[
 G(U)+c\sum_{j=1}^3(-1+\sum_{k\ne j}U_k)V_j
      +c^2 (V_1V_2+V_1V_3+V_2V_3).                           \tag{8}
\]
The highest contribution is evaluated completely at the one
column group. The three possible omitted positions require
no message. At a clause put \(a_j=l_{b_j}(U_j)\) and
\(q_j=(2b_j-1)V_j\). Degree zero gives \(1-\prod a_j\)
and any nonempty subset \(S\) gives
\(-\prod_{j\notin S}a_j\prod_{j\in S}q_j\) at degree
\(|S|\). In particular degree three needs no message either:
the clause side knows the sign and each column group knows
which of its factors to insert. All evaluations in a group
use one simultaneous assignment of its Eq2 bits.

For a fixed prescription send an exception code only on
deviating owners. An equality has one recipient and a
constant alphabet (the other four of its five choices).
A clause has at most three recipients. Send
its full alternative to each distinct recipient. The row
group checks consistency. Internal messages can be evaluated
locally. Nondeviations use the empty message. Thus at most
\(3h\) nonempty messages suffice. Part 1 uses the all-high
prescription, since every deviation costs at least one in
degree. Part 2 counts a deviation once at the row group,
irrespective of the number of messages. A variable of degree
two is one choice even though (8) sums three monomials.
Consequently there is neither a factor of three per such
variable nor a multiplicity for different decompositions
of one term.

**Cost.** Group candidate messages into ordered pairs of
groups and enumerate their nonempty counts. Rank subsets
of used positions on each list and concatenate their
constant-bit payloads, rejecting invalid strings. The
total length is
\[
     O(r^2+h\log(2+M/h))=O(M/R^{3/10}).
\]
The incident length at a group is \(O(r+M/r)\) by real
loads. A fixed profile can be split by its two sources.
At a source each factor in (8) of positive crossing weight
uses just one pair of groups. Clause factors are already
separated. Thus for a given physical assignment weight
coefficients can be taken separately per pair, keeping
the same Taylor variable throughout. Accumulate Taylor
degrees, crossing counts and deviation counts across groups
by allocation, using \(O(r^2\log M)\) bits including digits.
Without profile restrictions simply set all weight marks
to one. Group queries cost \(2^{O(M/r)}\) times polynomial
arithmetic. At scale \(S=\Theta(M/R^{3/10})\) these degrees
are \(O(S/\sqrt r)\), and the [second solver](joint-contraction.md)
after digit reduction gives exponent
\(O(S/\sqrt{\log r}+M/r+r^2\log M)=O(M/R^{11/20})\).
All polynomially many coefficient calls fit this bound.
\(\square\)

## 7. Summing one whole shore, including the middle degrees

There is a stronger family of partial scalar calculations. Use
only the **clause packet rows** for the local versus crossing
split, placing clause and variable rows in separate packets.
Keep the entire original affine variable factors, including
all their off-shift terms, without charging any crossing count
there. Assume for now that the clause row at position \(x\) in
packet \(p\) has a prescribed bit deciding between its local
and crossing contributions in the failure product. Write
\(B\) for the set of positions taking the crossing option.
The empty subset at a clause means the constant minus its
whole local failure product, as before. Consequently a fixed
\(B\) leaves a local clause factor and a separate product of
crossing linear forms on columns. A local clause factor still
involves three different column lists through the local forms.
Simply colocating the columns of each variable would not in
general separate it.

**Theorem 8 (all variable orders).** For arbitrary simple cubic
inputs there is one legal packing at which, for every retained
node, all Taylor orders and the full working precision, the
contribution of **all** choices of the variable factors and of
all clause subsets \(B\) with
\[
         3n-|B|\le h_*=\left\lfloor
                 M/(R^{1/20}\log R)\right\rfloor
                                                               \tag{9}
\]
has time exponent \(O(M/R^{11/20})\) in polynomial space. One
may keep the two separate crossing counts and any specified
Newton profile. In particular this includes every total count
\(\ge5n-h_*\). The packing can simultaneously satisfy the
low Taylor window in Theorem 7. A second version on that same
packing works at any prescribed set of **failed clauses** in
the inclusion-exclusion expansion of the deformed scalar, with
up to \(h_*\) changes. Here every row of a failed clause takes
its full failure factor, and clauses outside the set take the
constant one. Thus this second computation includes *all*
crossing counts on the chosen clauses.

**Construction for both versions.** Partition the original
variables into batches of size at most \(M^{3/4}\), with
\(O(M^{1/4})\) batches. Each batch owns all six incidences
per variable, three on the clause shore and three on the
variable shore. Require all packet operations and both ends
of every shared column to stay in its batch. Original clause
owners are the only operations that may be split.

To see that such a packing is legal, use independent uniform
full labels at the original row and column owners. Inside
each batch use two separate classes of packets according to
which shore the rows belong to. Write \(m_b\) for the number
of slots needed in such a batch-shore class and \(x_{b,p}\)
for the number of incidences of ordered pair \(p\). The
conditional-expectation calculation gives
\[
       \sum_{b,p}(x_{b,p}-m_b/D_0)^2\le6M.
\]
Minimize this conditional expectation plus that of the
corresponding global sum to bound each by \(12M\), if also
testing global loads. The same labels are used on every
incidence of a clause even across batches. For nearly equal
batches \(m_b=\Theta(M^{3/4})\) so \(m_b/D_0\gg\sqrt M+L\).
Pad every ordered pair in class \(b\) to
\(H_b=L\lfloor3m_b/(LD_0)\rfloor\), applying the source
orientation convention within each class. The padded totals
are at most \(3M\) and at most \(3M/r\) per symbol per
coordinate on each side. The identity matching of row and
column addresses is unchanged. The stated global collision
bound can also be kept at \(6M\) by minimizing the sum of
the two potentials: each expectation is at most \(M+3M/r^a\)
since distinct subdivided edges cannot share both ends.

For the low window, shuffle inside each batch-shore and pair
class. In [shift packing, Section 1](shift-packing.md) replace
the height by \(\min H_b=\Omega(M^{11/16})\). The real
density remains at most \(7/20\) for large \(M\) and the
collision term in the expected certificate count is now
\(M^{5/16+o(1)}\), still \(o(M^{3/4})\). The fresh-edge
argument only uses the actual graph, so crossing batch
boundaries at a clause needs no extra independence. The
same conditional-expectation construction applies. It can
also be used for the second version.

**Joint contraction.** At a fixed assignment of all column
bits within a batch, every affine row form, including its
Taylor polynomial and local and crossing pieces, is available
there. All variable equality factors can be multiplied in full
in that batch. For (9), prescribe the all-crossing term on
each clause. At this reference each incidence uses its
crossing form with the literal slope, and one designated
incidence supplies the minus sign. When a clause changes,
transmit its new choice to its three incidences. A nonempty
crossing subset replaces missing crossing factors by local
failure factors. The empty subset requires the constant one
minus a product. Use two different messages there, one for
the constant and one for the negative product, both charged
one change of the clause. They are different **summands**.
Only \(h_*\) clauses can change, since each loses at least
one crossing. Count the actual number of missing positions,
including three for either empty-subset summand.

For the inclusion-exclusion version use the exact identity
\[
  \sum_X\prod_v G_v\prod_C(1-\prod_{x\in C}l_{b_x}(f_x))
   =\sum_{S\subseteq[n]}(-1)^{|S|}
      \prod_B \sum_{X_B}\prod_{v\in B}G_v
        \prod_{\substack{x\text{ in batch }B\\ C(x)\in S}}
                                l_{b_x}(f_x).                  \tag{10}
\]
Here \(B\) indexes batches and \(S\) indexes the clauses
selected for failure. All three incidences use the same
membership decision. The inner sum is a function on the
selected clauses meeting the batch. This is the entire
unexpanded affine calculation, including cancellations
among all variable and clause crossing choices. The sign
is supplied just once per selected clause. For a Hamming
ball around any specified \(S_0\), send only flips.

Batch the clauses separately at the same capacity. Encode
the nonempty messages by subsets and payloads between pairs
of batches as before. There are at most \(3h_*\) messages
and \(O(M^{1/2})\) lists. Allocate list sizes, marker degrees
and digit choices. The two incidence ends receive the same
code, and the clause end checks consistency of all three.
This gives \(O(M/R^{1/20})\) bits and maximum incident length
\(O(M^{3/4})\). For a weight profile allocate one weight
per packet, checking pair totals at cost \(O((M/L)\log M)\)
in the exponent. Evaluate within a batch by enumerating the
column assignments and then physical row outputs, so even
an equality spanning three packets causes no mixed weight
extraction. With the outputs fixed every variable-side row
supplies an affine factor and an equality tensor on the
outputs. Take each packet weight on its own product, keeping
the common Taylor variable and the two crossing counts.
The batch query exponent is \(O(M^{3/4})\) up to logarithms.
Digit selection and Boolean contraction at scale
\(\Theta(M/R^{1/20})\) as in
[hidden sum, Proposition 1](hidden-sum.md) now give (9)'s
claimed cost. This proof actually allows both versions on
the **same** packing with the low window. \(\square\)

### What a dense endpoint actually contributes

**Proposition 9.** There are connected simple cubic examples with
uniform full inventory where the coefficient at Taylor order \(k\),
clause crossing count \(k\) and **total Newton weight** \(k\)
is nonzero at source precision, for both
\(k=3n-3\lfloor h_*/3\rfloor\) and \(k=3\lfloor n/2\rfloor\).
The second coefficient has exponentially many contributing clause
sets. Any nonempty subcollection of them still gives a nonzero
coefficient. Without the weight restriction the sign argument below
gives nonvanishing over the rationals.

Use \(r,L,F,K,n\) of Theorem 6. Split the repetitions into batches
of \(\asymp M^{3/4}/(2LF^3)\) repetitions. Within each batch make
the alternating cycle of Theorem 6. Choose a colour-one arc with
the same clause label in each cycle and rotate their clause endpoints
cyclically between batches. This joins all cycles. The incidence
belongs to its **variable's** batch. Complete the colour-zero
matching inside each batch avoiding prior neighbours as before.
The rotation retains each batch's triple inventory.

Repack separately for each batch and shore. Use identical numbers
of packets for each initial ordered pair of full words and use only
addresses \(0,\ldots,L/2-1\). At each address the swaps permute the
pair inventory. The real multiplicity per pair is divisible by
\(L/2\), so this costs \(2M\) padded slots and keeps all loads
legal. We do not impose the optional component test here.

Use all negative literals, so each clause gives \(1-f_1 f_2 f_3\).
At \(t=L/2+1\) every real row misses. Hence at order \(k\) and
clause crossing count \(k\) exactly \(k/3\) whole clauses use the
product, every one of their rows crosses, and the equalities supply
only their constant one. At most \(3n/r\) clauses have a
monochromatic position. Thus both selections are possible for large
\(u\), with at least \(\binom{n-3n/r}{\lfloor n/2\rfloor}\) choices
in the middle. After stripping \(2Lc_t\) from each first derivative,
where \(c_t=\mathcal C'(t)/\mathcal C'(0)\) is an odd unit, ordinary
entries are \(1/(t+x-y)>0\). Every crossing has real columns of
the required parity. The all-one assignment gives strict positivity
after the common sign is removed.

At weight \(k\) every crossing must use Newton degree zero. Its
stripped value is
\[
       \frac{\sum_{y\equiv x\bmod 2,\ y<L/2} X_{p,y}}
            {t+x-(x\bmod 2)} .
\]
The denominator is odd and at most \(L\). Multiply by the product
of these denominators over **all** \(3n\) clause positions, once
for the entire sum. The positive integer obtained is at most
\(2^{n+3n}L^{3n}\), counting choices and assignments and bounding
the numerator or unused denominator at each position. Therefore
the original valuation is at most
\((a+1)k+4n+3na=o(ML/u)\), also for any nonempty subcollection.
This accounts for precision at the marked weight. A height estimate
using all denominators independently on each row would be too large
for the unmarked sum. The degree-zero modes alone are cheap to
contract, so the example tests survival, not running time.
\(\square\)

## 8. Let the summand choose its own partition

**Theorem 10 (a changing partition).** Use the same packing and
window as in Theorem 8. Fix any order of the clauses. In (10)
start with the variable batches as separate parts. When a selected
clause meets several parts, merge them if their union has at most
\(W=\lfloor M^{4/5}\rfloor\) variables. Otherwise record a refusal
and keep the parts. The sum of **all** terms with at most \(h_*\)
refusals costs \(2^{O(M/R^{11/20})}\) time and polynomial space.
The selected set can have arbitrary cardinality. All crossing
counts, signs, equalities and profile options of Theorem 8 are
retained. One can extract coefficients by the number of refusals
and by the cardinality of the selected set.

More generally choose a reference bit at every clause, and run the
rule on the set of **changes** to that reference. The result holds
with any fixed reference. With the all-zero reference one can
instead process the row-subset expansion: a clause is active unless
its choice is the prescribed all-crossing term. In this version
one counts missing positions separately if desired.

**Proof.** Use the given order and guess just the list of indices
where a merge happened. There are \(q=O(M^{1/4})\) batches and
at most \(q-1\) merges. Replay the list in polynomial time, rejecting
any recorded merge of a single part or of excessive size. This
determines the partition just before every index. Each clause now
has exactly one of the following tests.

* A merge on the list must be active.
* If it already meets just one part, it is free.
* An unlisted feasible merge must be inactive.
* In all other cases an active choice costs one refusal.

A refused union stays too large under all subsequent mergers.
Thus the fourth class consists of clauses split across the final
parts for which a change is allowed. The other split clauses are
forced to their reference. Every forced reference in (10) separates
into a product of unary factors with a single designated incidence
carrying the sign, even when the reference bit is one. The
all-crossing reference in the other expansion separates as well.

Within one final part sum the original bits and all internal choices
subject to these tests. For a free clause this amounts to putting
the original signed factor back into the integrand. This step can
cancel terms before communicating any information. The local cost
is \(2^{O(W)}\) times polynomial arithmetic by the output enumeration
of Theorem 8. For each active split clause transmit its change as
in Theorem 8. Count it once at its clause batch. The bound on
incident length becomes \(O(W+q)\). The list costs \(O(q\log M)\)
bits. The overhead for all lists, pair counts, digits and profiles
remains \(O(M^{1/2}\log M+(M/L)\log M)\) in the exponent. With
\(S=\Theta(M/R^{1/20})\) one still has \(W+q=o(S^{9/10})\).
The same second solver therefore applies. Induction on the replay
proves that a choice satisfying all tests induces that very list,
so it is counted once even if many other partitions would fit it.
The reduction uses signed sums before digit extraction and is valid
modulo the working precision. \(\square\)

**Corollary 11 (freedom on every input).** Prepare the batches so
at least \(n/2-O(M^{1/4})\) clauses are internal before the first
merge. This guarantees a free Boolean cube of that dimension in
(10) around any reference, on every simple cubic input.

**Proof.** Join two variables when they occur together. In each
connected component of this ordinary graph there is a matching
missing at most one vertex. To see this, delete a nonempty set
\(S\) in the component. For each remaining component \(A\),
count the clauses meeting both \(A\) and \(S\). All their other
variables lie in \(A\cup S\). Their number of incidences in \(A\)
is a positive multiple of three, by cubicity after removing internal
clauses. Consequently their number of incidences in \(S\) is also
a positive multiple of three. Different \(A\)'s use disjoint
clauses, so at most \(|S|\) components remain. The perfect matching
criterion of Tutte applies in even order. In odd order first add
a universal vertex. Deleting it alone leaves one odd component,
deleting it with other vertices uses the bound just proved, and
keeping it leaves a connected graph. Remove its matching edge.

For completeness the criterion used here follows by enlarging
an even graph with at most \(|S|\) odd components after every
deletion \(S\) to an edge-maximal graph without a perfect matching,
if possible. Adding edges preserves the condition. Remove the
universal vertices. If all remaining components are cliques,
pair one vertex of each odd clique with a distinct universal
vertex and finish inside cliques and the remaining universal
vertices, a contradiction. Otherwise take an induced path \(x,y,z\)
of length two among the remaining vertices and a nonneighbour
\(w\) of \(y\). Adding \(xz\) or \(yw\) separately gives two
perfect matchings necessarily using the added edges. In their
alternating union these edges must be on the same cycle, since
otherwise one can avoid both by switching on one cycle. Removing
the two edges leaves two paths of even edge length. Join \(y\)
to the endpoint \(x\) or \(z\) of the other path and pair the
remaining vertices along each path. This again avoids both edges.


Choose one witnessing clause per matched pair. They are distinct
because triples cannot contain two disjoint pairs. The incidence
graph on these clauses and all variables is a pseudoforest:
each component with \(k\) clauses has at least \(2k\) variables,
so its \(3k\) edges do not exceed its vertex count. Maximum degree
is three. Set \(b=\lfloor M^{3/4}/32\rfloor\). Keep original
components of at most \(b\) variables intact, gaining **all** their
clauses. In larger original components at most \(n/b\) unmatched
variables occur altogether. In each selected pseudoforest component
with more than \(b\) vertices cut one cycle edge if necessary,
then root the tree and detach bottom-up subtrees when their current
size first reaches \(b\). Each detached piece has at most \(3b\)
vertices. At most \(O(n/b)\) edges were cut. Assign variables by
piece. Every selected clause not incident with a cut edge is
internal, including those in the untouched small pseudoforest
components. Pack nonempty pieces greedily up to the first total
of at least \(b\) variables per batch, merging any last short
batch with the preceding one. These are batches of the required
order and capacity. Use Theorem 8 with these batches.

No fast matching subroutine is needed for this time bound.
Start empty and flip augmenting paths of length at most \(2b+1\)
until none exist, by depth-first search. In the symmetric difference
with an optimal matching each unit of deficit requires a disjoint
longer augmenting path. Thus this costs at most another \(O(n/b)\)
unmatched variables in total. The graph has degree at most six, so
this implementation takes \(2^{O(b)}\operatorname{poly}(M)\) time
and polynomial space. \(\square\)

For comparison, choose the zero reference. Exactly half of the
internal clauses (rounded down) can be selected in
\(2^{n/2-O(M^{1/4}+\log M)}\) or more ways with no refusals. Even
\(2^{O(M/R^{11/20})}\) Hamming balls of radius \(h_*\) cover only
\(2^{o(M)}\) choices. This comparison counts expanded terms, not
nonzero contributions. The next question is what becomes of the
other clauses after the internal sum.

## 9. A sharp limit for free internal clauses

**Theorem 12.** There are connected simple cubic inputs for which
every partition into parts of at most \(W=(6n)^{4/5}\) variables has
at most
\[
                         n/2+O(n/\log n)
\]
internal clauses. Thus for a fixed packing of Theorem 10, even the
union over \(2^{o(n)}\) orders and references accepts at most
\(2^{n/2+o(n)}\) of the \(2^n\) masks in (10). For any fixed
\(0<\delta<1/2\), the exponent \(n/2\) is achievable in leading
order by Corollary 11 even when restricting to masks at distances
between \((1/2-\delta)n\) and \((1/2+\delta)n\) from zero, by
choosing a reference balanced on the external clauses.

**Proof.** Use three independent uniform permutations as the three
matchings. For a variable set of size \(s\le W\), the probability
that a specified \(k\) clauses lie inside is at most \((s/n)^{3k}\).
For \(k=\lceil(1/2+20/\log n)s\rceil\le s\), the union bound over
both sets is
\[
 \binom ns\binom nk(s/n)^{3k}
 \le (2e^2)^s(s/n)^{2k-s}.
\]
For large \(n\), \(\log(n/s)\ge0.19\log n\), so this is bounded
by \(2^{-3s}\). For every fixed \(s\) it goes to zero because
\(2k-s\ge1\). Summing by truncating this geometric majorant gives
\(o(1)\). Cases \(k>s\) are impossible. The graph is connected
with probability tending to one since a component with \(s\le n/2\)
variables has the same number of clauses, giving a union bound
\(\sum_{1\le s\le n/2}1/\binom ns=o(1)\).

Simplicity has constant probability. Given \(d=1,2\) previous
disjoint matchings the forbidden board has \(dn\) cells and \(d\)
in every row and column. For any fixed \(j\) the number of ordered
nonattacking \(j\)-tuples is \((dn)^j+O_j(n^{j-1})\) by deleting
collisions. The expected number of \(j\)-subsets hit by a random
permutation tends to \(d^j/j!\). Inclusion-exclusion truncated at
successive odd and even orders and then sent to infinity gives
avoidance probability tending to \(e^{-d}\), uniformly. Hence all
properties coexist. Sum the local bound over the parts.

For each list in Theorem 10 at most \(n/2+O(n/\log n)\) bits
are internal, with at most \(h_*=o(n)\) external changes. There
are \(2^{o(n)}\) lists per order. The central binomial coefficient
on the internal positions gives the converse. This counting
argument even permits an arbitrary collection of \(2^{o(n)}\)
partitions of the variables and one reference per partition,
with \(o(n)\) external changes. \(\square\)

### An omission test without a mark for the number of clauses

**Theorem 13.** For the inputs of Theorem 12 there is a single
legal packing with batches as in Corollary 11 and fixed negative
signs, such that **every nonempty family** of masks in (10) has
nonzero sum as a polynomial in Taylor order, clause crossing count
and total Newton weight at source precision. This is a simultaneous
statement for that packing. No small-component condition is used.
It also holds for any given cubic input with batches of those sizes.

**Packing.** Choose the labels within the two potential bounds of
Theorem 8. In each batch-shore class give every pair height
\(H_b=L\lfloor 5m_b/(2LD_0)\rfloor\), with identical numbers
of packets of each initial ordered pair. Each class has real load
\(m_b/D_0+O(\sqrt M)\) per pair, strictly between \(H_b/4\)
and \(H_b/2\) for large \(M\). At each address the swaps preserve
the ordered inventory, so fill all addresses below \(L/4\) and
place all remaining incidences below \(L/2\), without changing
any labels. Total padded load is at most \(5M/2\), and the
symbol loads at most \(5M/(2r)\). At coordinate zero at most
\(5M/(2r)\) positions in total are monochromatic, by padded
uniformity. Use the odd shift and units of Proposition 9.

**Proof.** Take the smallest cardinality \(d\) present in the
family. Among its masks choose the largest number \(k\) of
bichromatic clause incidences. Consider
\[
                  [z^{3d} c_{\rm clause}^{k} s^{k}],
\]
where \(s\) marks total Newton weight. Larger sets vanish at this
order. At size \(d\) the equality factors use only their constants,
each selected row takes its first derivative, and all bichromatic
rows must cross. Thus only masks attaining the maximum contribute.
After stripping \((-1)^d(2Lc_t)^{3d}\) all terms are nonnegative
and all contribute strictly at the all-one assignment. On a
bichromatic row use the same denominator as in Proposition 9.
On a monochromatic row the stripped form is the whole local sum
\(\sum_y X_{p,y}/(t+x-y)\). Clear it using the product of its
at most \(L/2\) positive integer denominators, each at most \(L\).
Use one such multiplier per monochromatic clause position even
if unused. With \(Q\) the combined denominator,
\[
 \log Q\le 3na+5MLa/(4r).
\]
The resulting integer is at most \(Q\,2^{4n}L^{3n}\). Even if
\(Q\) is even, ignoring its valuation gives an **upper** bound
on the valuation of the desired coefficient of
\[
       3d(a+1)+4n+6na+5MLa/(4r)=o(ML/u).
\]
This proves the result with the actual precision. The constant
mask case \(d=0\) simply gives \(2^{3n}\). \(\square\)

In particular remove the union in Theorem 12, counting its members
once. Even if all other cardinalities are handled separately and
only omissions of size \(\lfloor n/2\rfloor\) remain, the discarded
sum has a nonzero coefficient at order \(3\lfloor n/2\rfloor\).
This rules out deleting the remainder in a coefficient-preserving
algorithm. It leaves open cancellation **between weights or crossing
counts** at the final specialization. In fact it is important to
test precisely this last issue.

## 10. Removing both marks, even at a numerical evaluation

**Theorem 14 (one isolated mask).** Fix any simple cubic input
and the variable batches of Corollary 11. For a \(1-o(1)\) fraction
of masks \(S_*\) of size \(d=\lfloor n/2\rfloor\) there exists
a legal packing, depending on \(S_*\), with the following property.
Use negative clauses and \(t=L/2+1\). For **every** family
\(\mathcal A\) consisting of masks of size at least \(d\), let
\(Z_{\mathcal A}(z)\) be its sum in (10) with all crossing and
weight markers set to one. Coefficientwise on the whole disc,
\[
  Z_{\mathcal A}(z)\equiv
  2^{3n+3d}\,[S_*\in\mathcal A]\, z^{3d}
                 \pmod {2^{3n+3d+1}}.                         \tag{11}
\]
In particular this holds at \(z=1\) without extracting a Taylor
coefficient. The precision in (11) is below the source budget for
large \(u\).

**Making the address pattern.** Choose the full labels first as
in Theorem 8. For each clause designate one of its three positions
uniformly, independently. For random \(S_*\) as above, within each
batch-shore clause pair class of size \(x\), require
\[
 \#\{\text{positions outside }S_*\}\ge 0.4 x,\qquad
 \#\{\text{designated positions outside }S_*\}\le 0.19 x.
\]
Their expectations divided by \(x\) tend to \(1/2,1/6\).
Both variances are \(O(x)\): group occurrences by clause, each
having at most three positions, and use nonpositive covariance of
distinct outside indicators under sampling without replacement.
The designation is independent between clauses. There are
\(O(M^{1/4}D_0)\) classes and their minimum size is
\(\Omega(M^{11/16})\). Chebyshev and a union bound prove that
with probability \(1-o(1)\) both conditions hold everywhere.
Hence almost every target admits a designation. One can even fix
the designations simultaneously for this fraction of targets by
averaging. For that stronger choice the counts in each class can
also be balanced first: take a fixed designation with at most
\(0.35x\) designated incidences per class by conditional expectation
of the sum of squared deviations from \(x/3\), then use the same
variance estimate for the random mask.

For each batch-shore class of size \(m_b\) choose uniform height
\(H_b=L\lfloor 8m_b/(3LD_0)\rfloor\). Make equal numbers of packets
for every initial pair as in Theorem 13. In addresses below \(L/2\)
place \(\lfloor L/12\rfloor\) successive blocks of six. In each
block leave the last address empty, fill addresses 1 through 4
relative to its start, and fill address 0 optionally. Leave every
other address empty. In each pair class the number of mandatory
ends (relative address 4) is
\(E=(H_b/L)\lfloor L/12\rfloor=(2/9+o(1))x\);
the total real requirement lies between \(4E\) and \(5E\).
The swaps give exactly the same capacity for each pair at each
address. Thus one can choose optional slots to achieve the exact
real counts and put all designated outside positions at ends,
using only outside positions to fill the remaining ends. On the
variable shore there is no restriction on ends. This packing
uses at most \(8M/3\) slots and at most \(8M/(3r)\) per symbol
per side. It uses the same label and batch data for all these
targets. Only incidence placement needs to vary.

**The two-adic calculation.** For real rows and columns put
\(D_{xy}=t+x-y\), so \(2\le D_{xy}\le L\).
In fact for this pattern the largest real address is at most
\(L/2-2\), so \(D_{xy}<L\). The only possible multiple of
\(L/2\) is \(L/2\) itself, exactly at \(y=x+1\). On the disc,
\[
 W_{xy}(t+2Lz)=
 \frac{2Lc_t z}{D_{xy}}
 \prod_{\substack{-L\le j<L\\ j\ne t,\ y-x}}
       (1+2Lz/(t-j)).
\]
Every product factor is one modulo two. Consequently every
row form is divisible by four and
\[
       f_x/4\equiv z X_{p,x+1}\pmod 2
\]
with the right side zero at ends. Clause rows with a successor
have **distinct** such bits, since clause packets use only the
clause end of each shared column and translation is injective.

Expand one term of (10), including all its equality factors, into
monomials using \(j\) row forms. Summing any monomial on \(m=3n\)
bits with \(b\le j\) distinct bits contributes a factor \(2^{m-b}\).
The product is therefore divisible by \(2^{m+j}\).
Since \(j\ge3d\), only size \(d\), constant equality terms and
\(3d\) distinct bits can survive at the displayed precision.
Modulo two after this scaling, every position must have a
successor. This holds for all positions of \(S_*\) and fails
for every clause outside \(S_*\) in at least its designated
position. Exactly one choice contributes to that bit if the
target is present. This proves (11). \(\square\)

**Quantifiers.** For the graphs of Theorem 12 fix in advance a
subexponential collection of references and orders, using the
graph, labels and batches if desired. Some admissible target
of size \(d\) is missed. Pack for that target. Even after treating
every smaller mask separately, omitting the rest of the uncovered
masks now changes the actual numerical result at \(t+2L\).
In contrast to Theorem 13 the packing depends on what is to be
isolated. Reading its end positions reveals the exceptional mask.
This is a test for a proposed omission rule, not a lower bound
for an adaptive scalar algorithm. In particular (11) only
describes the first potentially visible bit of this tail.

## 11. Summing every mask in parallel near its own first bit

**Theorem 15.** On the packing of Theorem 14, or on any
batch-separated packing with all real addresses in
\([0,L/2-2]\), use \(t=L/2+1\), all negative clauses and
any \(0\le d\le n\). For the entire size-\(d\) sum of (10),
compute the polynomial in \(z\) modulo
\[
             2^{m+3d+h_*},\qquad m=3n,
\]
in polynomial space and time \(2^{O(M/R^{11/20})}\). One may
use any fixed polynomial-bit integral weights on the two choices
at each clause. The computation includes all masks, all Taylor
orders and repeated reads. The same conclusion holds with pair
weights on these choices replaced by polynomials of polynomial
degree in a constant number of additional scalar marks. No
Newton weight markers are used.

**Proof.** Split every row *after* summing its output as in (1):
\[
       f_x=4(z X_{\pi(x)}+2g_x).
\]
Here \(\pi\) denotes the successor slot, and its term is zero
when absent. The linear form \(g_x\) has integral polynomial
coefficients in the valuation ring by the product formula above.
In a clause selected in (10) call an occurrence of \(g_x\) an
error. At an equality call every nonconstant row use exceptional,
even a successor use. Write \(e\) for the number of clause errors
and \(l\) for the number of equality rows used (at most two per
equality by cancellation). Write \(j=3d+l\), and suppose \(b\)
distinct bits appear after expanding the linear forms. The sum
on the Boolean cube after taking out \(2^{m+3d}\) has factor
\[
                  2^{e+l}\,2^{j-b}.                          \tag{12}
\]
Indeed each equality row supplies \(4(f_x/4)\), every clause
error supplies an extra two and the Boolean sum gives \(2^{m-b}\).
Thus it suffices to consider \(e+l<h_*\). This normalization
uses no division of a residue of unknown higher bits.

An error clause specifies its nonempty subset of error positions
to the corresponding variable batches. It is forced selected.
At a batch enumerate all local equalities with their choices,
the destinations of the \(l\) equality rows and of its clause
errors, and multiply the corresponding coefficients of \(f_x/4\)
and \(g_x\). All destinations are in the batch, including a bit
used on both shores. This costs
\(2^{O(M^{3/4}\log M)}\) per batch query. Count the local
contribution to \(e+l\). For each bit receiving \(v>0\) such
reads multiply by \(2^{v-1}\). If the bit has an inverse
successor in a clause packet, send one flag to that occurrence.
A bit has at most one such inverse regardless of its variable
packet. At a clause every selected nonerror position must have a
successor. It contributes \(z\) and an extra factor two if
flagged. Error positions take no successor. The unforced clauses
can now add the selected and unselected choices locally, counting
selection by a scalar indeterminate and including its minus sign.
There is no interaction among unflagged choices since the clause
successor map is injective. The local factors just charged account
for exactly \(2^{j-b}\), including when many reads share a bit.
Use the full flag set prescribed by the batch, checking absence
as well as presence. The clause and variable incidences and the
inverse successor map are known at both endpoints.

There are at most \(e\) error-position and \(e+l\) flag messages.
They use fixed lists of total length \(O(M)\) between clause
batches and variable batches. Subset coding, degree allocations,
digit costs and the second solver are as in Theorem 8. At the
end multiply by the omitted scale. This proves the bound. At
\(h=1\), for unit choice weights, the normalized answer modulo
two is just
\[
     z^{3d}\binom{g}{d}\bmod 2,
\]
where \(g\) is the number of clauses with three successors.
This illustrates how a whole middle layer can cancel. \(\square\)

**Remaining gap.** At this shift the source asks for precision
of order \(ML/u\), whereas the extra precision furnished by
(12) is \(h_*\). Simply extending the same sparse coding to a
linear number of isolated flags would already use a linear bit
budget. A possible next test is to keep many rows of each batch
inside its local sum and measure the **joint** binary differences
of the resulting function of inverse-successor occupancies at
successive dyadic scales. The one-bit calculation alone does not
bound the number of independent flags in that sum.

**Corollary 16 (a shift interval and arbitrary signs).** There is
one legal packing for each input, independent of the signs, such
that the same calculation works at every retained
\[
                     L/2 < t \le 5L/8 .
\]
For arbitrary signs expand each failed clause as a product of its
individual literal factors. Group by the number \(p\) of selected
clause **row forms** after expanding these affine literals (not by
the number of failed clauses). For every \(0\le p\le3n\) compute
the whole layer modulo \(2^{m+p+h_*}\), also keeping failure-set
size if desired. This includes the entire numerical scalar modulo
\(2^{m+h_*}\). The layer-specific precisions are stronger than
this common modulus.

Use uniform height \(H_b=L\lfloor 3m_b/(LD_0)\rfloor\) in each
batch-shore class, and only addresses below \(3L/8\). Capacity
exceeds every pair load for large \(M\), since \(3\cdot3/8>1\).
Now \(0<t+x-y<L\) and the sole possible multiple of \(L/2\) is
attained at \(y=x+t-L/2\). In Theorem 15 replace the successor
by this partial translation. Its inverse in clause packets is
still unique. The row split is unchanged with that translation
since \(c_t\) is odd for the retained nodes. Indeed the valuation
of \(\mathcal C'(t)/\mathcal C'(0)\) is zero by comparing counts
of multiples of each power of two in the two translated intervals
of length \(2L\), with zero removed. A clause decides locally whether
to take its constant or its failure product, and in each literal
of that product whether to take a constant, a translated read or
an error with the appropriate signed slope. Only errors and flags
are communicated. Replace \(3d\) by \(p\) in (12) and allocate
\(p\) across clause batches. The proof is otherwise identical.
For instance \(1-\prod(1-f_x)\) has no constant term, and its two
constant choices cancel locally.

The common modulus is small relative to the normalization: the
unscaled scalar is always divisible by \(2^m\) on these discs.
The gain here is the ability to sum **all** Boolean choices at
each layer's own first \(h_*\) bits, not an evaluation to full
interpolation precision.

## 12. Reproduction and scope

Run `python -B experiments/shared_differences.py` from the
research root. The [script](../experiments/shared_differences.py)
writes [integer results](../results/shared_differences.json).
It checks 26,976 two-pole identities and 5,916 Smith comparisons,
the two-sided inverse convolution on 512 assignments over the
rationals, and the slot permutation and common-reader tests on
131,072 addresses of a reduced inventory. Three signed examples
compare (8) and (10) with physical summation modulo \(2^{256}\)
at fixed evaluation points, including the zero entries above
degree six on the equality side. A separate check uses 79
nonempty subcollections of the degree-zero example. The replay
check covers 6,144 masks including reference changes and checks
signed sums and uniqueness. The matching test covers 2,065
labelled simple cubic inputs with three through five variables.

For (12) the final test is a full \(K_{3,3}\) with a clause and
a variable packet per variable, the latter reading the same bits
in reverse order. Use \(L=16\), real addresses 0 through 2,
\(t=9,10\), \(z=1,-2\), signs 0, 173, 511. Compare ten layers
against all 512 assignments in each of twelve trials, to eight
bits after the layer-specific scaling. These small local fixtures
test the algebra. They do not instantiate the asymptotic load
or probability proofs. None of these new results is Lean-checked.
