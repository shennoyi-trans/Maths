# How much precision survives a signed sum of cubic SAT instances?

This note continues [shared differences](shared-differences.md).
All logarithms are binary. Write \(M=6n\), \(m=3n\),
\(R=\log M\), \(u=\lfloor\sqrt{R/64}\rfloor\), \(L=2^{2u}\)
and \(D_i=L/2^i\). We use the same signed cubic input and Cauchy
kernel, with one Boolean variable per original incidence shared
by its two subdivision ports. This work is separate from the
Lean library.

## 1. The baseline for any claim about precision

At the target time exponent \(M/R^{11/20}\), one can already
obtain the entire scalar polynomial on **every** retained disc
modulo
\[
             2^{P_i},\qquad
       P_i=\left\lfloor MD_i/R^{3/5}\right\rfloor.              \tag{1}
\]
Indeed take the original group letters of length \(u\), split by
the usual tiles and apply [joint contraction](joint-contraction.md)
at precision \(P_i\). The bit length is
\(O(r^2+\sqrt{P_iM/D_i})=O(M/R^{3/10})\); incident lengths are
\(O(r+M/(R^{3/10}\sqrt r))\) with \(r=2^u\).
The digit solver there saves a further \(\sqrt u\). Coefficient
extraction for a constant number of polynomial-degree global
marks can be done by allocating their degrees among groups with
\(O(r\log M)\) bits. In particular this applies to the row-count
layers of Corollary 16 in the preceding note. The exceptional-read
calculation there is useful for identifying the first bits and
which terms cancel, but (1) is a stronger time/precision guarantee.
The remaining factor relative to the tapered schedule is
\(\Theta(R^{1/10})\). Even all the coefficients at (1) fall
below the [general interpolation threshold](relay-packing.md),
since \(uP_i/D_i=o(M)\). The threshold by itself concerns a
larger class of polynomials than actual contractions.

## 2. A signed determinant with only two choices at each row

We work with the [original Cauchy kernel](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
The retained discs are \(T=t+2Lz,\ -L\le t<L,\ v_2(t)=i<u\).
A content bound means a bound on **every coefficient** in the disc
variable \(z\) and any indicated marks. Use the 2-adic integers for
the proof. All inputs and outputs can equally be reduced modulo the
indicated powers of two.

Let \(d=2k\), \(J=\{0,\ldots,d-1\}\), and
\(\Delta(I)=\prod_{a<b\in I}(b-a)\), \(V_s=\prod_{h=0}^{s-1} h!\).
For \(I\subseteq J\) of size \(k\) put
\[
 c_I=(-1)^{\sum_{j\in I}j-\binom{k}{2}}
           \frac{\Delta(I)\Delta(J\setminus I)}{V_k^2}.
                                                               \tag{2}
\]
Both Vandermonde ratios are integers, as seen by taking the
determinant of \((\binom{j}{h})_{j\in I,\,0\le h<k}\).
In particular \(c_{[0,k)}=1\).

**Lemma 1.** Suppose the two choices at row \(j\) are \(F_1(2j)\)
and \(F_0(2j)\), where both series have integral coefficients,
possibly in a ring of power series in additional variables. Then
\[
 v_2\left(\sum_{|I|=k} c_I
     \prod_{j\in I}F_1(2j)\prod_{j\notin I}F_0(2j)\right)
       \ \ge\ k^2+v_2(V_{2k}/V_k^2)=2k^2-k .                 \tag{3}
\]
Also \(\sum c_I=0\). The bound is sharp for unrestricted series.

**Proof.** By Laplace expansion the sum is a determinant. Its
first \(k\) columns are \(\binom{j}{h}F_1(2j)\) and the next
\(k\) are \(\binom{j}{h}F_0(2j)\), in increasing order of \(h\).
Constant unit choices give repeated columns. By triangular column
operations replace the binomials with \(j^h\), accounting for
the divisor \(V_k^2\). Expand the series column by column. With
orders \(n_c\) the powers of \(j\) are \(h_c+n_c\). Repetition
kills the determinant. Otherwise
\(\sum n_c\ge\binom{2k}2-2\binom k2=k^2\), supplying \(2^{k^2}\).
Every remaining alternant in the integer addresses contains the
whole \(V_{2k}\), by polynomial divisibility by the Vandermonde
over the integers. The expansion converges coefficientwise since
we substitute even arguments. The extra valuation is
\(\sum_{h<k}(v_2((2h)!)+v_2((2h+1)!)-2v_2(h!))=k(k-1)\).
Taking \(F_1(X)=X^k,F_0=1\) gives equality. \(\square\)

## 3. A single legal layout, even with connected incidence graph

Fix an integer \(u\ge2\), put \(r=2^u,\ a=2u,\ L=2^a\),
\(Q=r^a,\ H=2^{60u^2}\), and take
\[
                 M=9LuQ^2 H.
\]
Thus \(R=64u^2+2u+\log(9u)\) gives back the prescribed \(u\).
Use \(u\) equal cohorts of cells. Each cell has three clauses
\(P,Q',S\) and three variables \(x,y,b\). The first two clauses
use \(x,y,b\). The last uses \(x,y,b_{\rm next}\) in one cycle
through **all** cells. There are 18 real subdivision ports per
cell. Every variable occurs three times and every clause has
three distinct variables. Fix the order of the three variables
as written, coding a forbidden assignment by \(4x+2y+b\) or its
successor version.

Here are details ensuring that the cyclic wiring costs no inventory.

* In cohort \(i\), for each ordered pair of full words \((A,B)\)
  make \(H\) bundles of 18 parallel packets of length \(L\).
  Real addresses are precisely those with bit \(i\) zero. Use
  the pair \((A,B)\) at zero, swapping its two symbols at each
  set bit of the address. Call the resulting words \(A_j,B_j\)
  at address \(j\). Every cell there initially uses row word
  \(A_j\) for all six vertices and column word \(B_j\) for all
  nine shared bits. One packet serves each port role.
  At any fixed address the swap permutes the full inventory.
* Order cells in runs of constant row word, one run per word.
  End every run with a cell with the same chosen column word
  \(B_*\), available by uniformity. The outgoing link of a cell
  uses that cell's column word. Inside each run the variable end
  of this link uses the old slot for that link, now belonging to
  the next variable of the same row word. Across run boundaries
  cyclically permute the variable-end slots of the outgoing
  links, using the slot at the end of the **destination** run.
  Its column word is \(B_*\) as required. All other ports stay
  in place. This specifies an actual bijection of the slots,
  with the two ports of each subdivision bit owned by one column
  vertex. In particular none of the three \(P\) packets changes.
* Each full ordered pair occurs \(M/Q^2\) times on real slots,
  twice that with padding. Every symbol on either side occurs
  \(M/r\) times per coordinate, and the packet count is \(2M/L\).
  These are the packet-lemma conditions, with zero squared load
  discrepancy. One may use the padding allowance in that lemma
  even when the maximum actual load would permit fewer packets.
  The construction does not claim that the conditional-expectation
  implementation chooses this packing.

In cohort \(i\) divide each bundle's real positions into blocks
\[
      x_j=b_0+2^{i+1}j,\quad 0\le b_0<2^i,\quad
      0\le j<d=D_i/2,\qquad k=d/2 .
\]
Independently in each block take \(I\) of size \(k\), with
reference \(I_*=[0,k)\). Write \(p_j=2\,{\bf1}_{j\in I}\) and
\(p_j^*=2\,{\bf1}_{j\in I_*}\). The forbidden words of
\(P,Q',S\) are respectively \(p_j,4,2-p_j^*\).
Only **one literal per cell** ever changes. Give the resulting
formula \(\mathcal I\) the integer weight \(c(\mathcal I)=\prod c_I\).

**Lemma 2.** The original count is odd exactly on the reference
formula. Its signed sum with the weights above is odd.

**Proof.** Fix the incoming \(b\) and outgoing \(b_{\rm next}\)
and sum the four assignments of \(x,y\). Modulo two the transfer
matrix with these row and column indices is
\[
                     \begin{pmatrix}
                {\bf1}_{p_j=p_j^*}&0\\1&0
                       \end{pmatrix}.
\]
Indeed in entry \(00\) the three forbidden pairs are distinct
exactly for agreement. Entries \(01,10,11\) exclude two, one
and zero distinct pairs. The trace of the cyclic product gives
the assertion. The reference weight is one. \(\square\)

## 4. Cancellation on every retained disc

**Theorem 3.** Let \(Z_{\mathcal I}\) denote the full signed SAT
contraction under this one packing and the same deformation
parameter at every port. Then
\[
  \sum_{\mathcal I}c(\mathcal I)=0,\qquad
  \sum_{\mathcal I}c(\mathcal I)Z_{\mathcal I}(0)=1\pmod2 ,
\]
whereas for **every** retained \(t\) of level \(i\)
\[
 v_2\left(\sum_{\mathcal I} c(\mathcal I)
                   Z_{\mathcal I}(t+2Lz)\right)
 \ \ge\ B_i:=\frac{MD_i}{72u}\left(1-\frac{2}{D_i}\right).
                                                               \tag{4}
\]
This holds coefficientwise even with the total number of
crossing reads, the number of failed clauses selected in the
inclusion-exclusion expansion, and the total number of clause
row forms marked simultaneously. Set marks to one at the origin.

**Proof.** Fix the complete shared Boolean assignment \(X\).
Use the [row sum](shared-differences.md) on the actual three
packets for each clause. In a block of cohort \(i\), a row form
in a \(P\) packet has the shape
\[
 \frac{\mathcal C(t+2Lz)}{2^i\mathcal C'(0)}
   \sum_{y\ {\rm real}}\frac{X_y}
     {(t+b_0-y)/2^i+2Lz/2^i+2j}.
\]
For \(v_2(t+b_0-y)<i\) the displayed constant in the
denominator may be fractional. Its **inverse** is integral.
For \(v_2(t+b_0-y)\ge i\) the valuation equals \(i\) because
bit \(i\) of \(y\) is zero and \(y\equiv b_0\bmod 2^i\).
Thus the inverse denominator has an integral series in \(2j\)
with integral power series coefficients in \(z\) in either
case. The prefactor is integral by the grid product valuation.
For this disc the crossing test compares the two endpoint
symbols at coordinate \(i\). The row symbol is fixed throughout
the block. Inserting the crossing variable in the summands,
or a common row form marker, preserves the series description.
Substitute the three forms in
\(1-w\prod_{\ell=1}^3 l_{p_\ell}(f_\ell)\) for the two words
\(p=0,2\), with \(w\) the failure marker.

The only varying factors are these \(P\)'s. The weighted sum
at fixed \(X\) therefore factors over all blocks. No independence
of the physical bits is used, and the other cohorts contribute
integral polynomials. Apply (3) to the
\(Q^2H\,2^i=M/(9uD_i)\) blocks of cohort \(i\), each with
\(k=D_i/4\). Adding the valuations gives (4). Summing the
shared assignments preserves the bound. The other two identities
are Lemmas 1 and 2. \(\square\)

**Corollary 4 (fixed affine recovery).** Supply all disc
coefficients, including the joint marks just described, at
any precisions \(P_t\le B_{v_2(t)}\). There is no sign-independent
affine additive reconstruction of the original count, even to
parity, on this family. Here affine means a constant plus a
homomorphism from the additive subgroup generated by transcript
differences to the answer group, after subtracting one fixed
transcript. This covers linear interpolation with exact divisions
when well-defined on that subgroup. It allows the rule to know
the fixed graph and packing.

Indeed summing the asserted identities with the integer weights
would give zero by (4) and the vanishing weight sum, contradicting
Lemma 2. Reduction to parity also rules out the corresponding
counting-precision rule. In particular (1) is eventually inside
this forbidden region, since \(72u/R^{3/5}\to0\). Even multiplying
(1) by \(o(R^{1/10})\) does not suffice. Uniform proportional
precision \(P_i\sim K D_i\) thus has the same order threshold
\(K=\Theta(M/u)\) for this recovery model as the general upper
bound from [full-disc interpolation](relay-packing.md).

**Nonuniform schedules fixed before packing.** More generally take
\(N=uH\) repetitions per pair in total and allocate \(N_i\) to
cohort \(i\), allowing zero. The proof gives
\(B_i=(M/72)(N_i/N)(D_i-2)\). For any predetermined schedule
with
\[
      \sum_i \frac{\max_{v_2(t)=i} P_t}{D_i-2}
                             \le \frac{M}{72}(1-u/N)
\]
choose each \(N_i\) by rounding up the required fraction times
\(N\), then distribute leftovers. The same contradiction holds
for that packing. This last quantifier is weaker than one layout
against all adaptive allocations.

The result concerns a signed relation among actual input scalars.
It does not exhibit two formulas with identical transcripts.
The cycle is deliberately easy to count directly. Packing
selection, recovery using the signs, nonlinear decoding and
compression **at** working precision remain separate questions.

## 5. Products across shifts and partial access to the signs

A stronger variation uses the same cycle and two choices per
varying clause. It protects against products involving many
different shifts. We specify the precision of a product carefully.

Fix \(1\le h\le u\), set \(g=\lceil\log(2h)\rceil\),
\(\rho=2^{-g}\). A feature is a product of any finite positive
number of transcript coordinates using at most \(h\) **distinct
disc centres**. The feature is supplied modulo the smallest
input modulus in the product. Different Taylor degrees and the
three marks from Theorem 3 are permitted. Repetitions are free.
We allow an affine additive map on differences of the resulting
feature vectors as in Corollary 4, with any finite list of features.
In particular one may multiply values from different discs before
interpolating, or linearly combine monomials. This is a model
with a specified precision convention. It does not allow taking
high digits of arbitrary canonical lifts of a product as extra data.

**Theorem 5.** There is one connected, exactly balanced packing,
depending on \(u,h\), on which the following procedure cannot
recover parity on every choice of signs. First read adaptively
at most
\[
             q=\left\lfloor\frac{\rho M}{144u(1+\rho)}\right\rfloor
                                                               \tag{5}
\]
individual signs. Then use the above feature recovery rule,
chosen arbitrarily as a function of those answers. This holds if
\[
              P_t\le\frac{\rho M D_i}{1152u(1+\rho)}
                       \quad(i=v_2(t)<u).                     \tag{6}
\]
With no preliminary probes, one may replace the right side by
\(\rho M(D_i-2)/(144u(1+\rho))\).

**Proof.** For each cohort \(i\) and each full pair use \(H\)
full bundles and \(H\) sparse bundles. In a sparse bundle take
the residue \(b_0\bmod 2^{i+1}\) of each address as a bit vector
of length \(i+1\). Use all affine maps from these bits to \(g\)
bits equally often, one per bundle. This is possible since
\(2^{g(i+2)}\mid H\). An entire residue class is real if the map
vanishes there. For each residue the frequency is \(\rho\), and
for each pair of distinct residues the joint frequency is
\(\rho^2\). Indeed in a random scalar output bit, varying one
coefficient where the inputs differ and the constant realizes
all four output pairs equally. Independent output bits multiply
these frequencies. Empty packets may be retained as padding.

The new \(M=18LuQ^2H(1+\rho)\) gives the same \(u\) from \(R\).
The padded ratio is \(2/(1+\rho)\). Each ordered pair still has
exactly uniform real and padded loads by the fixed-address swap.
Use the single cycle of Section 3, with reference signs on the
full bundles. On every occupied residue in a sparse bundle use
(2) and the reference signs of Section 3, now allowing all
\(0\le b_0<2^{i+1}\). For full bundles one can for instance take
\(p_j=p_j^*=0\) everywhere.

Consider a nonconstant product. Let \(i\) be the **largest**
valuation among its disc centres \(t_s\). In cohort \(i\) a real
residue \(b_0\) is good if none of the residues \(b_0+t_s\)
modulo \(2^{i+1}\) is real. All these targets differ from
\(b_0\). The union bound conditional on occupancy gives at
least \(1-h\rho\ge1/2\) good fraction among its occurrences.
Thus at least
\[
                G=Q^2H\,2^i\rho
\]
blocks are good. The set can depend on the product. The weights
on all formulas will be the **same** for all products.

Open each factor with its own independent copy of the complete
shared assignment, disc variable and markers, taking coefficients
last. On a good block \(v_2(t_s+b_0-y)\le i\) for every real
column of the three packets. The argument in (4) applies using
\(2^i\) in the denominator even for the lower levels. Every
relevant group bit of the row is constant on the block. Multiply
the series for a fixed choice of the sign across *all* copies
before applying (3). The remaining factors are integral. The
weighted relation thus vanishes to precision \(G(2k^2-k)\),
where \(k=D_i/4\), giving the stated no-probe bound for the
product, since its guaranteed precision is at most that of a
factor at level \(i\).

For probes follow the answers on the all-reference formula.
Within each sparse block freeze both members of every pair
\((j,j+k)\), \(0\le j<k\), touched by a probe, to their reference
signs. Probes of constant signs have no effect. Of the remaining
\(2l\) positions choose \(l\) for word 2. Use the signed weights
of (2) in the remaining order, replacing \(V_k^2\) by
\(\Delta(J_0)\Delta(J_0+k)\), where \(J_0\subseteq[0,k)\)
lists the remaining first members. For \(l=0\) use weight one.
These are 2-integral rationals, and the reference weight is
one. Indeed, for each modulus \(2^a\le k\) each residue has
even total size and the reference halves it, minimizing the
number of within-part pairs equal modulo \(2^a\) by convexity.
At larger powers there are no coincident addresses since \(k\)
is a power of two. Summing these counts gives the valuation
comparison. Clear the odd denominators per block, preserving
the odd reference weight.

The monomial determinant proof now gives valuation at least
\(l^2\). The full remaining Vandermonde divided by the reference
product is an integer, so one may ignore this extra gain. Each
nonempty block still has zero total weight. On good blocks
\(\sum l\ge Gk-q\ge Gk/2\) when taking any \(G\) of them,
since \(Gk/2=\rho M/(144u(1+\rho))\).
Cauchy-Schwarz gives \(\sum l^2\ge Gk^2/4\), precisely (6).
There is at least one nonempty block. All surviving inputs
follow the same probe path, and Lemma 2 still singles out the
reference. Apply the additive contradiction to the feature
vectors. \(\square\)

**Scale.** For example, take \(h=\lfloor R^{1/10}/10000\rfloor\)
for sufficiently large sizes (equivalently choose \(h\) using
\(64u^2\) in place of \(R\)). Since \(\rho>1/(4h)\),
\(1+\rho\le 3/2\) and \(u\le\sqrt R/8\), (6) includes (1),
even with a polynomially growing number of different shifts
in each product. More generally every \(h=o(R^{1/10})\) fits
eventually. This is a constraint on the use of low-precision
data after contraction. It is not a running-time lower bound.

## 6. Retaining the boundary modes and local information

**Proposition 6.** All the preceding impossibility statements
still hold if the transcript distinguishes the **entire list of
multiplicities of the crossing Newton modes**, not just the total
crossing count. For a mode with tile difference index \(b\), put
\(\eta_b=b+v_2(b!)\). For a list \(e\), one may even supply its
coefficient divided by
\(2^{\sum_{\tau,b}e_{\tau,b}\eta_b}\) to the original transcript
precision, where \(\tau\) includes the packet. Equivalently these
particular raw coefficients may be supplied with that many
extra bits. No bound on the cost of making such a transcript
is assumed.

**Proof.** Use the [finite Newton expansion](dense-common-cauchy.md)
on a disc of level \(j'\). On a crossing tile
\(y=y_0+2^{j'+1}l\) write \(R_0=T+x-y_0\) and \(s=2^{j'+1}\).
The row multiplier for the mode is exactly
\[
 \frac{\mathcal C(T)}{\mathcal C'(0)}
       \frac{s^b b!}{\prod_{l=0}^b(R_0-sl)}.                 \tag{7}
\]
This follows by taking successive forward differences of
\(1/(R_0-sl)\). The column factor
\(\sum_{l\ {\rm real}}\binom lb X_l\) is independent of the
row. Each denominator has valuation at most \(j'\) at the centre,
even for padded addresses. Divide each denominator by \(2^{j'}\),
and divide (7) by the proposed \(2^{\eta_b}\). The remaining
scalar factor is \(\mathcal C(T)/(2^{j'}\mathcal C'(0))\) times
the odd part of \(b!\). All inverse factors have integral series
in \(2j\) on a good block at level \(i\ge j'\), because its row
increment after scaling is \(2^{i-j'}(2j)\). Which tiles cross
is fixed there. On all other rows the divided multiplier is at
least integral. Insert one variable per mode and use the same
proof before extracting coefficients. \(\square\)

**Proposition 7 (separate side information for each feature).**
In Theorem 5 at the precision (6), allow each feature separately
to be multiplied by an arbitrary integer-valued function of at
most \(\lfloor Gk/8\rfloor\) signs, possibly chosen by its own
adaptive decision tree. Here \(Gk=\rho M/(72u(1+\rho))\) is
independent of the product. Allow any number of these features,
so their union can see all signs. Allow sign-only features of the
same type. This variant starts without the common probes (5).
The impossibility still holds, including the divided modes of
Proposition 6.

**Proof.** Expand each decision tree into indicators of its paths.
Use the original integer weights (2) for all features. Fixing a
sign at a varying position inserts a zero in one of the two
choices at that row. Thus at most \(s\) rows of a block need
arbitrary integral pairs in place of the two common series.
With \(s\) such exceptions the determinant still has valuation
at least
\[
                      2k^2-k-4ks.                            \tag{8}
\]
Indeed, in the monomial version of Lemma 1 expand along the
exceptional rows. In the remaining columns the distinct powers
have sum at least \(\binom{2k-s}2\), while their initial powers
sum to at most \(k(k-1)\). This loses at most \(2ks\) in the
series orders. Removing one address from the full Vandermonde
costs at most
\(v_2(j!(2k-1-j)!)\le v_2((2k-1)!)<2k\).
The divisor \(V_k^2\) has not changed. This proves (8).
Summing over \(G\) good blocks gives at least
\(G(2k^2-k)-4k(Gk/8)\ge Gk^2/4\).
For a sign-only feature at least one block has fewer than \(k\)
exceptions. Subtract the first half of its columns from the
second. The resulting \(k\) columns are supported on fewer than
\(k\) rows, giving exact zero. The common weighted relation
therefore survives all these additional coordinates. \(\square\)

## 7. Using the same differences to save communication at full precision

Return to any packet packing with the original grouping and
\(O(M/r)\) **padded** symbol loads per side. Fix one retained
disc, precision \(P=O(MD_i/u)\), and
put \(s=2^{i+1},\, d=D_i/2\). Separate the two crossing directions
of each packet. Denote a directed packet by \(p\). The rows in it
belong to one group and the columns to the other. Local entries
are kept intact. Tile each end by the residue modulo \(s\).

For tiles \(x=x_0+sj,\ y=y_0+sl\), write
\(A=\mathcal C(T)/\mathcal C'(0)\) and \(R_0=T+x_0-y_0\).
Apply **both** finite differences to the same kernel. The exact
multiplier of \(\binom ja\binom lb\) is
\[
 K_{ab}=(-1)^a\frac{A\,s^{a+b}(a+b)!}
                  {\prod_{v=-b}^{a}(R_0+sv)},\quad 0\le a,b<d.
                                                               \tag{9}
\]
Indeed a negative-step difference is minus a positive-step
difference translated by one negative step. Take the combined
difference of order \(a+b\) starting at \(-b\). Every denominator
has centre valuation \(\nu=v_2(t+x_0-y_0)\le i\). Hence, with
\(a_0=\log L\) and \(\omega_j=j+v_2(j!)\),
\[
 v_2(K_{ab})=a_0+1-i+\omega_a+\omega_b+
 v_2\binom{a+b}{a}+(i-\nu)(a+b+1).                            \tag{10}
\]
Here valuation means content. Equality follows from multiplicativity
of content, with the common factor \(A\) of exact content
\(a_0+1\). The carry cost and the extra cost of remote residues
are nonnegative. This is a finite counterpart of the
[two-sided power expansion](column-bridge.md).

A term choosing \(k_p\) crossing reads in direction \(p\) has
row and column costs \(U_p=\sum\omega_a\), \(V_p=\sum\omega_b\),
respectively. In particular the column cost and count alone
are statistics of the original one-sided finite Newton expansion.
They survive summation over the new row modes unchanged.

**Theorem 8 (choose the cheaper end separately).** In polynomial
space and time \(2^{O(M/R^{11/20})}\), compute the contribution
at **full precision**, including any Taylor order, of all terms
satisfying
\[
            \sum_p\min(U_p,V_p)\le W,\qquad
               W=\lfloor MD_i/R^{3/5}\rfloor.                \tag{11}
\]
One can also restrict the triples \((k_p,U_p,V_p)\) by any
polynomial-time test. In particular, in the original one-sided
expansion this computes **all** layers with
\[
      P-W\ \le\ \sum_p\big((a_0+1-i)k_p+V_p\big)<P,           \tag{12}
\]
as well as all layers with \(\sum_p V_p\le W\). Both statements
include the whole physical sum over the same shared variables.
The window (12) is measured using actual divisibility, not the
cheaper price \(b+1\).

**Proof.** Guess the triples per directed packet once, costing
\(O((M/L)\log M)\) bits, and use a fixed tie rule. Reject
\(k_p>L\) or combined cost at least \(P\) by (10). In each
direction keep the list of mode multiplicities only on the
cheaper end, with the total number of occurrences fixed at
\(k_p\). The dearer end performs the entire substitution locally.

More explicitly, index the row modes by \(\alpha=(x_0,a)\)
and the column modes by \(\beta=(y_0,b)\).
Write \(C_\beta=\sum_{l\ {\rm real}}\binom lb X_{y_0+sl}\).
The row vertex uses a formal input \(Z_\alpha\) with coefficient
\(\binom ja\) in its row form. For transmitted row multiplicities
\(m_\alpha\) it extracts \([Z^m]\) and the column vertex uses
\[
           [v^{V_p}]\prod_\alpha
               \left(\sum_\beta K_{\alpha\beta}\,
                          v^{\omega_b} C_\beta\right)^{m_\alpha}.
\]
For transmitted column multiplicities \(n_\beta\) the column
vertex instead uses \(C^n\), and the row vertex substitutes
\(Z_\alpha=\sum_\beta w^{\omega_a}K_{\alpha\beta}Y_\beta\)
and extracts \([w^{U_p}Y^n]\). In both cases a read uses one
mode at each end. Check the count and cost of the transmitted
list explicitly. These are the two evaluation orders of the
same multinomial identity, so there is no double counting even
when the selected direction changes with the triple. For a
given assignment of the local physical input and output bits,
the row factors separate over packets. Each extraction costs at
most \(2^{O(L\log L)}\) operations by streaming the choices,
including digit arithmetic up to polynomial factors. At a
group use the original tensors on the **same** assignment for
all its factors, then sum. This permits cycles and repeated reads.

There are \(O(M/D_i)\) end tiles in total. For positive indices
\(\omega_j\ge j\), so the partition estimate of
[joint contraction](joint-contraction.md) gives
\(O(\sqrt{W M/D_i})\) bits plus rounding per packet by
Cauchy-Schwarz. Zero modes need at most \(O((M/D_i)\log M)\)
additional bits even with fixed-width counters. Rank the lists
per packet by the suffix count recurrence using the given
count and weight. A group touches \(O(M/(rD_i))\) tiles under
the padded symbol loads.
Thus the maximum incident length is
\(O(M/(R^{3/10}\sqrt r)+(M/(rD_i))\log M)\) with those loads.
The digit solver at scale \(M/R^{3/10}\) proves the time claim.
For (12) every other term in the row expansion already has
valuation at least \(P\) by (10). This is why the resulting
answer for (12) does not depend on how we truncate the row
cost. \(\square\)

**Corollary 9 (choose per read).** Replace (11) by the weaker
restriction
\[
            \sum_{\rm reads}\min(\omega_a,\omega_b)\le W.     \tag{13}
\]
Split each directed packet into two channels, with multipliers
\(K_{ab}{\bf1}_{a\le b}\) and \(K_{ab}{\bf1}_{a>b}\). Use
separate triples for the two channels. Each physical row form
contains their sum, and an individual crossing read makes just
one choice in its expansion. On the first channel transmit the
row list and on the second the column list, even if both are
active simultaneously. The total transmitted weight is (13).
The number of tiles and triples increases by at most twofold.
This proves the claim. One may also choose between (13) and
an exact unrestricted per-packet computation inside each group
when the two endpoints are colocated.

The residual problem in this representation is the sum with
left side of (13) above \(W\) and total cost below \(P\). There
is room for this when both sides have comparable costs, since
\(P/W\) grows like \(R^{1/10}\) at interpolation precision.
A saving limited to a constant factor in (10) would leave
this range open.

## 8. A whole surviving tail, and a test independent of row orientation

It is legal to number the **real prefix** of a row tile backwards
in (9), starting from the last real row. For a tile with gaps one
can instead reverse the entire tile. Reversal changes the row
step to \(-s\), with the same factor \(s^{a+b}(a+b)!\) but no
alternating sign, and denominator offsets \(-(a+b),\ldots,0\)
from the new starting difference. Both valuation and complexity
proofs are unchanged. Column numbering stays fixed, so (12)
still refers to the same one-sided layers.

**Proposition 10.** On the uniform unary family of
[dense common Cauchy, Section 3](dense-common-cauchy.md), with
the real-prefix reversal, the omitted part of (13) changes the
actual unmarked coefficient at the working precision for all
sufficiently large sizes. In forward numbering use charge
\(C=\sum\min(a,b)\). For **every** integer cutoff from zero
through \(B_1h(h-1)-1\), the entire omitted tail changes the
same unmarked coefficient.

**Proof.** Recall the parameters \(n=2h,\ h\sim L/(32\sqrt u)\),
\(t=n+1\), \(B_0\) bundles, \(B_1=(1-1/r)B_0\) bichromatic,
\(M=2(L+n)B_0\). Here \(n\) counts short rows per bundle only.
Every positive unary packet has real addresses \(0,\ldots,n-1\).
A full negative packet and two unary equality companions complete
the bundle. At order \(nB_0\) in \(z\) the positive rows must
each take their first derivative coefficient, and every negative
row its constant. The centre has no pole on any real positive
pair. No higher differences involving padded addresses are
needed since binomials vanish past the actual prefix. Remove the
common factor
\[
 (2Lc_t/H_0)^{nB_0}
       [2^t(2-c_t)^{L-t}]^{B_0},\qquad
 c_t=\mathcal C'(t)/\mathcal C'(0),\quad
 H_0=\operatorname{lcm}(1,\ldots,4h).
\]
The remaining kernel is \(H_0/(t+x-y)\) with positive integer
entries. In reverse numbering **every mixed difference** on
the real rectangle is strictly positive by the equal-step
formula. All other factors are nonnegative, including after
the assignment sum. Take all source bits one. In each
bichromatic short packet take \(a=b=h/2\) at each of the last
\(h/2\) row indices in each parity tile in the new order, and
zero indices elsewhere. These choices exist since \(4\mid h\).
Their charge in (13) is at least \(B_1h^2/2\), exceeding \(W\)
eventually as \(R^{3/5}/u\to\infty\). Hence the whole omitted
sum is positive after scaling. It is bounded by the full
positive sum, at most \([2^n(nH_0)^n]^{B_0}\). Using
\(\log H_0\le16h\) as in the cited calculation, its valuation
after restoring the factor is at most \(64 B_0h^2\), below the
working precision \(24ML/u\). The same proof works at any
precision above that valuation bound.

For the forward version use the integer charge
\(C=\sum\min(a,b)\) in place of (13), also allowed in the
algorithm since \(j\le\omega_j\le2j\). At fixed \(C\) all
nonzero contributions have sign \((-1)^C\) after **summing
over the larger row indices first**. To see this, fix the
physical assignment and each column mode \(b\) in one row.
If its minimum is \(m<b\), one has \(a=m\). If \(m=b\) the
tail over \(a\ge b\) has sign \((-1)^b\). Indeed write
\(1/q=\int_0^1 x^{q-1}\,dx\) for each positive denominator.
The column difference contributes
\((x^{-2}-1)^b\ge0\). For a physical row index \(j\ge b\)
the remaining sum is the Taylor remainder of
\((1-y)^j\) after orders below \(b\), at \(y=1-x^2\).
It has strict sign \((-1)^b\) on \(0<x<1\), also for
\(b=0\). All integrals converge by the real rectangle bounds.
Local reads have charge zero and positive kernel. The sign
therefore factors over rows. All assignments and allocations
at the same total charge add with that sign.

Every integer charge from zero through \(B_1h(h-1)\) is
attainable, since each crossing row of index \(j\) permits
\(0,\ldots,j\) using the all-ones assignment in its packet.
For the height estimate sum absolute values **before** collapsing
the tails. A mixed difference is bounded by \(2^{a+b}H_0\).
Summing with the two binomial factors over their indices gives
at most \(n H_0 3^{2h}\) per row. Thus the same valuation
estimate with \(2nh\log 3\) added inside the per-bundle
bound is at most \(80B_0h^2\), still below \(24ML/u\).
For a tail \(C\ge q>0\), order the positive rows arbitrarily
and partition by the first row reaching \(q\) and the exact
individual charges of all preceding rows. If their sum is
\(c<q\), the pivotal row must have \(a,b\ge q-c\).
For each fixed \(b\ge q-c\), the same integral remainder,
now starting at \(q-c\), has sign \((-1)^{q-c}\). Subsequent
rows are completely summed and have their original nonnegative
values. Multiplying by the preceding sign \((-1)^c\) gives
\((-1)^q\) for every nonzero part. There is a nonzero part by
taking all bits one and filling the preceding rows to capacity.
This argument is at fixed assignment, so sharing a bit even
between the pivotal row and all other rows causes no problem.
The absolute height estimate applies to the entire tail.
Thus in particular discarding \(C>W\) gives an incorrect
unmarked coefficient. \(\square\)

These tests use unary SAT rather than the cyclic cubic input
of Sections 3–6. The unary family can be summed directly by
bundle. The conclusion concerns dropping read layers, including
after the physical sum, not arbitrary ways to combine them.

## 9. Reproduction

Run `python -B experiments/alternating_reads.py` in the research
root. The [script](../experiments/alternating_reads.py) writes
[results and source hashes](../results/alternating_reads.json).
These are finite algebra and inventory checks outside Lean.

* Compare subset sums and an independent determinant recurrence
  up to 16 positions, and check the sharp valuations of Lemma 1.
  Directly count original cycles of two, four and six cells at
  each balanced sign choice. Audit a reduced alphabet packing
  with 4,096 cells and 73,728 ports, checking the run boundaries,
  both labels and all owner degrees.
* Test 288 individual physical blocks at fixed assignments,
  86,720 subset denominators, 6,651 sign restrictions on an
  extremal series pair and 163 sets of shift residues. On a
  sparse 16-slot fixture at shifts 1 and 2, form a product using
  divided, individually marked column modes. Its 6,190 nonzero
  terms modulo \(2^{100}\) have minimum valuation 24, versus
  the guaranteed six. These tests use numerical points on the
  discs. The coefficientwise conclusions use the proofs.
* Test (9)–(10) against 3,504 rational mixed differences. For
  three crossing reads and one local read on the same four
  shared bits, compare direct summation, double expansion and
  the two-channel substitution. Of 298 nonzero joint layers,
  181 have strictly lower read-by-read charge than the minimum
  of the two aggregate weights. This counts layers, not elapsed
  time saved. Finally check both orientations of the scaled
  short packet with four, six and eight rows, on all assignments,
  including the signs of every nonempty tail.

The next algorithmic question is to retain the pivotal-row
identity **without enumerating the prefix**. After fixing the
physical assignment the unrestricted suffix reconstructs the
original row product. A compressed summation would need to
combine that suffix with the prefix on the same bits. Treating
them as independent would change the contraction.
