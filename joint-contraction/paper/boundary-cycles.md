# When two SAT boundaries cancel and when a permutation prevents it

Research note, 15 December 2026. We contract **between** two collections
of blocks before representing the result. See [sign jets](sign-jets.md)
for the earlier scalar counterexample and [joint contraction](joint-contraction.md)
for the time budget. All results below are mathematical derivations with
finite checks, separate from the Lean width theorem.

## 1. A pair of actual clause blocks

Each block has six variables \(x_0,\ldots,x_5\), indexed by the edges
of \(K_4\) in lexicographic order on vertices \(0,1,2,3\).
At each vertex take the OR of its three incident variables. For edge
\(i\) use the positive sign at its smaller end, and XOR its value at
the larger end with bit \(i\) of an integer \(s\) (least significant
bit first). Two more clauses have forms
\[
 (a\oplus d_0)\vee(x_i\oplus d_i)\vee(x_j\oplus d_j),
 \quad (b\oplus d_o)\vee(x_k\oplus d_k)\vee(x_l\oplus d_l).
\]
Here \(d_i\) is bit \(i\) of \(d\). Inputs are \(a,b\), outputs are
\(x_0,x_o\). The two blocks use the following data.

| Block | \(o\) | \(ij\) | \(kl\) | \(s\) | \(d\) |
|---|---:|---|---|---:|---:|
| \(A\) | 1 | 23 | 45 | 50 | 63 |
| \(B\) | 5 | 12 | 34 | 56 | 38 |

Connect each output exactly once to an input of another block,
by using that variable at the indicated occurrence. Every variable
now has three occurrences. All clauses are ternary on distinct
variables. Each input is a **shared** variable of the original CNF.
Fix row index \(2a+b\) and column index \(2x_0+x_o\). Summing the
four private variables gives
\[
 A=\begin{pmatrix}6&8&14&10\\4&6&12&8\\2&4&10&6\\1&3&9&5\end{pmatrix},
 \quad B=\begin{pmatrix}4&4&8&8\\4&4&5&5\\7&7&12&12\\7&7&8&8\end{pmatrix}.
\]
Both have rank two over the rationals. Yet
\[
 AB=(112,90,68,57)^{\mathsf T}(2,2,3,3).
 \tag{1}
\]
The reversed product has rank two (the upper left minor is \(-336\)).
Equation (1) is an exact cut: it drops both middle wires and separates
the two external boundaries, even inside a larger network with arbitrary
other connections. The six clauses of each block are jointly responsible.

## 2. The order of the wires matters

Take \(n\) copies of each type. Connect the first output of \(A_j\)
to the first input of \(B_j\) and the second output of \(A_{j-1}\)
to the second input of \(B_j\) with cyclic subscripts. Let \(T_n\)
be the resulting \(4^n\) by \(4^n\) integer matrix, before the inputs
of \(A\) and outputs of \(B\) are closed. General separate bijections
of the two colors give a tensor product over cycles of the relative
permutation, up to reordering the external ports.

**Theorem 1.** For \(n=1\) the rank is one. For \(n\ge2\),
\[
       \operatorname{rank}_{\mathbb Q}T_n=3\cdot 2^{n-2}.
 \tag{2}
\]
For a general permutation with \(f\) fixed points and \(c\)
nontrivial cycles on \(m\) blocks of each type, the base-two
logarithm of the rank is
\[
           m-f-c\log_2(4/3).
 \tag{3}
\]
Thus the gain on one long cycle is constant in bits, whereas matching
both colors identically makes the entire boundary disappear.

### Two changes of basis

The following factorizations have odd denominators, hence also hold
at every binary precision:
\[
 A=L_A R_A=\tfrac13\begin{pmatrix}26&-2\\20&-2\\14&-2\\11&-2\end{pmatrix}
 \begin{pmatrix}1&1&1&1\\4&1&-8&-2\end{pmatrix},
\quad
 B=L_B R_B=\begin{pmatrix}4&24\\4&9\\7&32\\7&12\end{pmatrix}
 \tfrac15\begin{pmatrix}5&5&4&4\\0&0&1&1\end{pmatrix}.
\]
Each row of \(R_A\) and each column of \(L_B\) splits as a tensor
product of two binary vectors. Taking the inner products on each
color gives
\[
 U=\begin{pmatrix}11&7\\-10&-5\end{pmatrix},\quad
 V=\begin{pmatrix}2&11\\5&35\end{pmatrix},\quad
 T_n=L_A^{\otimes n} K_n R_B^{\otimes n},\qquad
 K_n(x,y)=\prod_j U_{x_j y_j} V_{x_{j-1} y_j}.                 \tag{4}
\]
Both outer factors have full rank over the rationals. Their middle
matrix for \(n=1\) is the entrywise product of \(U,V\), of rank one.
For rational rank only, scale rows and columns of \(K_n\) by nonzero
factors. Since the two cross ratios are \(q=11/14\) and \(q^{-1}\),
the resulting matrix is
\[
                q^{\sum_j(x_j-x_{j-1})y_j}.
\]
This last rescaling is **not** used at binary precision.

### A path-space proof of (2)

For a path of length \(n\), fix its starting bit \(x_0\) and ending
bit \(x_n\), and span all rows in variables \(y_1,\ldots,y_n\).
Call the four spaces \(E,F,G,H\) in endpoint order \(00,01,10,11\).
Each has dimension \(2^{n-1}\): for fixed start, rows are a basis,
by separating first bits and then inducting on the suffix. The two
first-bit vectors are independent since \(q\ne1\). Put
\(a=(1,1), b=(1,q^{-1}), c=(1,q)=(1+q)a-qb\).
Appending one step gives the next spaces
\[
 E'=Ea+Fb,\quad F'=Ec+Fa,\quad G'=Ga+Hb,\quad H'=Gc+Ha ,
\]
where juxtaposition appends a tensor factor. Write \(I=E\cap H\),
\(J=F\cap G\). We claim inductively that
\[
 I\subset F+G,\quad J\subset E+H,\qquad
 \dim I'=\dim J'=\dim I+\dim J .
\]
At length one \(E=H=\langle a\rangle,\ F=\langle c\rangle,\ G=\langle b\rangle\),
and the two inclusions hold. For \(I'\), equate \(ea+fb=gc+ha\).
This gives \(f=-qg,\ e-h=(1+q)g\), so \(g\in J\) is arbitrary
by the second inclusion, with solution freedom \(I\). To prove
the new inclusion, choose \(g=u+v\) with \(u\in E,v\in H\).
Then \(e-(1+q)u=h+(1+q)v\in I\subset F+G\). Hence
\[
             ea+fb=uc-qvb+(e-(1+q)u)a\in F'+G'.
\]
For \(J'\) equate \(ec+fa=ga+hb\). Now \(h=-qe\),
\(g-f=(1+q)e\) and \(e\in I\) has freedom \(J\) in the other
variables. Write \(e=u+v\), \(u\in F,v\in G\).
Then \(f+(1+q)u=g-(1+q)v\in J\subset E+H\), and
\[
            ec+fa=-qub+vc+(f+(1+q)u)a\in E'+H'.
\]
This proves the induction. Starting with dimensions \(1,0\) gives
\(\dim I_n=2^{n-2}\) for \(n\ge2\). Closing the path gives row
space \(E+H\), proving (2).

## 3. Arithmetic at binary precision

For an integer matrix \(D\), let \(r_p(D)\) be the minimum inner
dimension in a two-factor decomposition modulo \(2^p\). This is
the number of Smith factors of valuation below \(p\): the surviving
diagonal gives an upper bound. Its image needs that many generators
by reducing the image modulo twice itself. A submodule of a module
generated by \(k\) elements over this chain ring needs at most \(k\)
generators, by lifting to a free module and diagonalizing. This gives
the lower bound. Multiplying by integral matrices cannot increase
\(r_p\). If one can extract \(2^h I_d\) by integral left and right
multipliers over the two-local rationals, then \(r_p\ge d\) for \(p>h\).

**Theorem 2.** The middle matrix of (4) at parity has rank equal
to the number of independent sets of the cycle (one for a loop).
The physical boundary satisfies
\[
 r_1(T_n)=1,\qquad r_p(T_n)\le\sum_{i=0}^{\min(n,p-1)}\binom ni,
 \qquad r_{2n}(T_n)\ge 2^{n-1}.                              \tag{5}
\]
More generally
\[
      r_{2d+1}(T_n)\ge 2^d,\qquad 0\le d<n .                 \tag{6}
\]
Thus at linear precision there are exponentially many surviving
states, even though parity on the whole physical boundary sees one.

**Proof.** In (4) modulo two, the column bit \(y_j\) must equal one
except at a descent \(x_{j-1}=1,x_j=0\), where either value is allowed.
The possible descent sets are exactly independent sets: for any such
set put a one precisely before each member. Rows are distinct monomials
in the bits \(y_j\), indexed by complements of descent sets, and are
linearly independent after duplicates are removed by Boolean inversion.
By contrast, column one (index 1) of \(L_A\) is even, and column zero
has a unit. Row zero of \(K_n\) survives, and \(R_B\) has a unit minor.
This proves the parity assertion. A string of \(i\) ones on the latent
\(x\) boundary already costs at least \(i\) bits, proving the upper bound.

For the lower bound, row 00 of \(L_A\) divided by two and row 11
form an invertible two-local matrix (the determinant is \(-5/3\)).
Equivalently, extracting either coordinate costs at most one bit.
To avoid paying this cost on frozen sites use the integral row
combination of rows 10 and 11 giving \((1,0)\). On \(d\) consecutive
sites leave both coordinates free and extract them at cost \(d\).
Freeze all other \(x\)'s at zero. Use a right inverse for \(R_B\),
and set all \(y\)'s outside the free path to one. All factors outside
are units, possibly depending on the last free \(x\), so they can be
removed by unit row scaling.

The remaining path starts with zero. Generate its output bits \(y_j\)
from **right to left**, keeping the bit \(x_{j-1}\) available. Each
step is block diagonal with blocks
\(U\operatorname{diag}(V_{b0},V_{b1})\), where \(b=x_{j-1}\).
The determinants have valuation one for \(b=0\) and zero for \(b=1\).
Inverting the path costs at most \(d\) further powers of two by the
adjugate formula. We have extracted \(2^{2d} I_{2^d}\). In fact
\(r_{2d+1}\ge2^d\), implying (5) and (6). No rational rescaling
by an even denominator in the cross-ratio argument is needed. \(\square\)

## 4. Can the outside really detect the difference?

The exterior can be restricted to genuine SAT formulas. Use a one-input,
one-output block on the same six edges, output \(x_0\), four positive
vertex clauses, and clauses on \(a,1,4\) and \(2,3,5\) (digits are edge
indices). Change only the signs of \(a,x_1\) in the first of these
two clauses. In order of the two-bit mask with the incoming bit first
as least significant bit, enumeration gives the four transfer rows
(flattened, input then output)
\[
   D=\begin{pmatrix}
   13&19&15&24\\15&24&13&19\\12&18&15&24\\15&24&12&18
   \end{pmatrix},\qquad \det D=45 .
\]
Insert such a block on each of the \(2n\) return wires from the
outputs of \(B\) to the inputs of \(A\), in a fixed bijection.
The resulting scalar counts for all sign choices are
\(D^{\otimes 2n}\) applied to a fixed permutation of the entries of
\(T_n\). These are connected cubic formulas with \(24n\) variables,
so \(24n+1\) bits suffice for exact counting. Their original internal
subnetwork and all of the connections are fixed. Only the exterior
literal signs vary.

**Corollary 3.** A replacement of the open network giving the same
answers on these exterior tests modulo \(2^p\) must preserve the
entire matrix modulo \(2^p\), since 45 is odd. A replacement factoring
linearly across the indicated boundary therefore needs at least
\(2^{n-1}\) states at counting precision. This assertion allows
arbitrary internal computation in each half and uses actual external
tests. It is about reusing a fixed summary before seeing the exterior.
The proof uses exponentially many possible tests, not an efficient way
to recover a matrix by querying counts.

## 5. A direct scalar algorithm when returns also respect the blocks

There is a useful way around the preceding boundary rank on the same
connected family. Return the two outputs of \(B_j\) to \(A_j\) by
any local matrix \(C_j\) on two bits, including a product of two
different probe matrices above. Sum over the external bits first.
Then in (4) the return contributes
\(D_j=R_B C_j L_A\) on \(y_j,x_j\). The scalar is exactly
\[
        \operatorname{tr}\prod_{j=1}^n H_j,\qquad
        H_j(b,x)=\sum_{y=0}^1 V_{by}U_{xy}D_j(y,x).           \tag{7}
\]
All denominators are units. There are just two states at every
step, even when the exact open rank is \(3\cdot2^{n-2}\).
Equation (7) uses the signs of the given exterior *before* compressing.
It works with varying local returns and multiple cycles.

More generally the two copies of the latent bit at either side of
each \(U,V\) interaction can be kept as individual Boolean variables.
With two separate return bijections the return factor graph need
not follow the cycles. There is still a precise compression test:
take the local matching \(A_j\to B_j\) as above, with the other color
given by a permutation \(\pi\), and attach a separate two-bit transfer
matrix per return wire (including direct identity). Let \(k\) be the
number of return wires whose source and target block indices differ.
Pin the **input to the target** of each of these \(k\) wires. Its
matrix now gives a unary factor at its source, and its pinned value
gives an indicator at its target. This produces a separate local
\(C_j\) for each \(j\), depending only on incident pinned bits.
The cycle matrices can be multiplied over any consecutive segment
for a fixed assignment of the incident bits. When a segment is too
large, transmit one Boolean matrix index between adjacent segments.
This permits dense crossing **within** a segment as well.

For a concrete asymptotic bound put \(M\) equal to the real slot count
including any constant-size SAT return gadgets and let \(R=\log_2 M\).
Partition cycles into segments of size at most \(M^{1/2}\), using
\(O(M^{1/2})\) cuts in total (short cycles may be closed separately).
If \(k=O(M/R^{1/20})\), the target scalar exponent \(O(M/R^{11/20})\)
follows from the source contraction theorem via the digit reduction
of [joint contraction](joint-contraction.md). Here are details for
the number of entries and the precision. Batch the segments and
short cycles into \(O(M^{1/2})\) bins of capacity \(2M^{1/2}\)
in blocks. Keep one wire per cut and displaced return, joining two
bin tensors, insert Eq2 on each, and sum within-bin such wires
inside the bin. A bin entry needs at most \(2^{O(\sqrt M)}\) operations
by direct enumeration, including (7). The remaining network has
\(b=O(k+\sqrt M)\) wires before subdivision, maximum degree
\(O(\sqrt M)\) and \(O(\sqrt M)\) non-Boolean tensors. At the
desired precision enumerate one binary digit per bin with cost
\(2^{O(\sqrt M\log M)}\), computing bin entries modulo the requested
precision using odd inverses. The inner Boolean sum needs only \(b+1\)
bits. The scale \(s'=\lceil C M/R^{1/20}\rceil\) covers \(2b\)
edges, precision and the degree and oracle bounds with slack.
Its exponent \(O(s'/\sqrt{\log s'})\) gives the claim. This
particular sufficient condition has a small physical separator.
The open rank calculation alone gives no bound for general returns.

## 6. A linear number of arbitrary return wires at full precision

**Theorem 4.** In the two-color construction let the first return
connect \(B_j\) to \(A_{\rho(j)}\) and the second return connect
\(B_j\) to \(A_{\tau(j)}\). Use any independent integer two by two
transfers \(C_j,E_j\) on the respective wires, including the identity
and the four exterior probes. The second permutation \(\tau\) is
unrestricted. Write the first forward matching as the identity and
the second as \(A_i\to B_{\pi(i)}\). Define
\[
 k=\#\{j:\rho(j)\notin\{j,\pi^{-1}(j)\}\}.
\]
The full scalar can be computed in \(2^k\operatorname{poly}(M)\)
time and polynomial space for polynomial-bit returns. With constant
size CNF gadgets it can also be computed in the target time whenever
\(k=O(M/R^{1/20})\).

Indeed \(R_B(y,(i,l))=P(y,i)\) for
\(P=\frac15\left(\begin{smallmatrix}5&4\\0&1\end{smallmatrix}\right)\),
independently of \(l\). Eliminate each of these second outputs by
summing its return matrix over its first index. At \(A_i\) this
gives unary weights \(w_i(b)=\sum_l E_{\tau^{-1}(i)}(l,b)\).
The complete remaining scalar on independent latent bits \(x_i,y_j\) is
\[
 \sum_{x,y}\prod_j
 U_{x_j y_j} V_{x_{\pi^{-1}(j)}y_j}
 W_j(y_j,x_{\rho(j)}),\qquad
 W_j=P C_j (I_2\otimes w_{\rho(j)}^{\mathsf T}) L_A .          \tag{8}
\]
In particular displacement of a second return does matter if the
unary weights differ. Each good first return merges by entrywise
multiplication into a forward edge. Pin \(x_{\rho(j)}\) at the
\(k\) remaining returns, replacing the interaction by a unary and
an indicator. Sum each resulting cycle by two by two products.
To get the second bound, leave the \(k\) bits as shared indices
and use the bin construction in Section 5, with cuts on the cycles
of the \(U,V\) edges. This also works if the good matching alternates
between different forward colors on different cycles. For \(k=0\)
there may still be a linear number of displaced second returns.
More generally one may drop any rank-one \(W_j\) as two unary factors
before charging \(k\), using a primitive integer vector after odd
denominators are cleared.

### Small physical separators are not required

Take \(\pi\) a single cycle and \(\rho\) the identity. Use direct
returns. Some choices of \(\tau\) have no sublinear balanced edge
separator even though (8) uses just two states. Contract each
connected \(A_j,B_j\) pair to a point, keeping the cycle edges
and the uniform permutation edges of \(\tau\). For any fixed set
of \(s\) points with \(n/4\le s\le n/2\), its image is a uniform
\(s\)-subset. The probability that at most \(\delta n\) images
leave it is at most
\[
   \sum_{h\le\delta n}\binom{s}{h}\binom{n-s}{h}/\binom ns
   \le(n+1)^2\,2^{(2H_2(\delta)-H_2(1/4))n}.
\]
Sets cutting at most \(\delta n\) cycle edges number at most
\(2(n+1)2^{H_2(\delta)n}\), by listing transition locations.
Taking \(\delta=1/100\) gives strictly negative total exponent.
Thus some choices have no cut of that size, also on complementing
sets up to \(3n/4\). The underlying incidence gadgets all have equal
constant size and are connected internally. A balanced cut (both
sides at least one third) cutting \(o(n)\) edges splits only \(o(n)\)
gadgets. Rounding those to one side would yield the excluded cut
since each gadget has bounded degree. Subdivision into Eq2 also
preserves this argument by assigning each column to its variable.
The algorithm is deterministic for every supplied permutation.

### What remains after all three matchings are free

With direct returns \(W=\left(\begin{smallmatrix}22&-12/5\\
5/3&-4/15\end{smallmatrix}\right)\) has determinant \(-28/15\).
For arbitrary \(\rho\), (8) is an interacting binary model on
three perfect matchings. A simple scalar cancellation test can
be made at every vertex by summing \(y_j\) first. For a single cycle
put \(a=x_j,b=x_{\pi^{-1}(j)},c=x_{\rho(j)}\). Its local tensor is
\[
             F(a,b,c)=\sum_y U_{ay}V_{by}W_{yc}.
\]
Modulo two, \(W\) retains just its entry \(10\), and the second
columns of \(U,V\) are odd. Hence the only global assignment left
has all \(x=0,y=1\), independently of both permutations. At higher
precision the valuations give an exact expansion around this state.

## 7. Arbitrary return permutations, without a sparse wiring assumption

For direct returns the exact scalar has the following form. Order
the entries of \(G\) by the binary index \(4a+2b+c\):
\[
 G=(1837,220,4855,592,1595,188,4175,500),\qquad
 Z=3^{-n}\sum_{x\in\{0,1\}^n}
        \prod_j G(x_j,x_{\pi^{-1}(j)},x_{\rho(j)}).             \tag{9}
\]
Indeed \(3F(a,b,c)=(-1)^{a+c}G(a,b,c)\), and the two signs cancel
globally because \(\rho\) is bijective. The second returns have already
disappeared. Each site with \(x=1\) contributes at least two bits
of valuation via its unique appearance as \(c\).

**Theorem 5.** For all three permutations one can compute \(Z\bmod
2^p\) in polynomial space and time
\[
 \operatorname{poly}(n,p)\cdot
 2^{O(\min\{p,\ (k_0\log(2+n/k_0)+n^{7/8})/\sqrt{\log n}\})},
 \qquad k_0=\min(n,p).
 \tag{10}
\]
In particular the target applies through
\(p=O(n/((\log n)^{1/20}\log\log n))\). The first method is
useful for small precision and gives a local description of the
cancellations. The second uses the source theorem.

**First method.** Make the graph on the \(n\) sites by joining any
two distinct indices appearing in a common factor of (9). Its degree
is at most six. Divide the \(c=1\) entries by four, and divide all
entries by 1837. Denote by \(f(S)\) the product of these modified
entries when \(S\) is the set of ones. Then \(f(\varnothing)=1\)
and \(f\) is multiplicative over separated components. Write
\[
 P_D(t)=\sum_{S\subseteq D}f(S)t^{|S|},\qquad
 Z=(1837/3)^n P_{[n]}(4).
\]
All calculations can use rational numbers. To get \(p\) bits, keep
through degree \(h=\min(n,\lfloor(p-1)/2\rfloor)\). Compute the
formal logarithm through this degree by
\[
 \log P_{[n]}=\sum_{D\text{ connected},\,1\le |D|\le h}
        \sum_{E\subseteq D}(-1)^{|D|-|E|}\log P_E
                   \pmod{t^{h+1}} .                            \tag{11}
\]
Indeed the unrestricted formula is Möbius inversion. Disconnected
sets cancel by additivity of the logarithm. At degree \(j\) every
term of its power expansion uses at most \(j\) sites, so sets larger
than \(j\) cancel too. Enumerate connected sets by closed walks of
length \(2(|D|-1)\) following a spanning tree, accepting only the
canonical ordered depth-first traversal of a deterministic tree
rooted at the least site of the visited set. At most
\(n6^{2(|D|-1)}\) walks are tried per size. Directly summing over
\(E\) and subsets costs \(3^{|D|}\) times polynomial work. Invert
the logarithm by the ordinary coefficient recurrence over the rationals
before reducing modulo \(2^p\). Coefficients of \(P_E\) have common
denominator \(1837^n\); truncated logs have common denominator
\(h!\,1837^{nh}\). The inverse recurrence represents coefficients
of \(P_{[n]}\), so reducing fractions keeps all sizes polynomial.
This proves the first bound with no division by two in the residue ring.

**Second method.** Batch the factors and separately batch the
variable sites into sets of size \(\lceil n^{3/4}\rceil\).
For each pair of batches list the occurrences joining them, retaining
repeated indices. Guess the number of ones in each list, with sum
at most \(3h\); this costs \(2^{O(\sqrt n\log n)}\) choices. Share
the enumerative subset code of each list between its two batches.
The site batches enforce equality. Invalid codes give zero. The
factor batches return products in (9). The total bits are
\(O(\sqrt n+k_0\log(2+n/k_0))\) by the binomial bound on the
concatenated list. To ensure the degree condition of the source
solver, pad its scale to at least \(n^{7/8}\). Indeed the batch
degree is \(O(n^{3/4})=o((n^{7/8})^{9/10})\). Apply the binary
digit reduction to the factor batches (their integer products have
polynomially many bits). The Boolean sums need only the code length
plus one in precision; there are \(2^{O(n^{1/4}\log n)}\) digit
choices. Constant factors in the scale absorb the edge and precision
bounds. Both overheads are covered by (10).

There is a second sharp feature of this example: the term \(x=\mathbf1\)
in (9) has valuation exactly \(2n\). At exact counting precision
\(12n+1\) all supports survive the elementary termwise valuation
test (each factor costs at most four bits). Thus the arbitrary-return
estimate in (10) still needs a further idea at full precision.

## 8. A checkable full-precision test on general networks

The small blocks were found by testing sums over actual clauses.
The following criterion can be used on a supplied grouping without
assuming that those two particular blocks occur. It is stated for
ordinary Boolean SAT contractions with \(M\) ports up to constant
factors. Put \(R=\log_2 M\). Partition vertices into small connected
regions of at most \(O(\log M)\) ports. Sum their internal assignments
with the external indices fixed, keeping integer entries. Any
nonzero matrix flattening of such a table of rank one may be split
into two independent tensors. Use a primitive nonzero column and
integer multipliers, which exist by Bézout. Retain signs. A zero
table makes the whole answer zero. In particular one can split off
a single port with equal columns. One may also join neighboring
regions before testing as long as the tabulated size stays logarithmic.
This entire calculation, including trying every local bipartition,
takes polynomial time for polynomially many such operations.

**Criterion.** After these operations suppose the tensors can be
partitioned into paths and cycles with at most a fixed constant
number of bits per consecutive bond, apart from \(k\) designated
Boolean connections. If \(k=O(M/R^{1/20})\) and the decomposition
is supplied or constructed in the target time, the exact count
can be computed within \(2^{O(M/R^{11/20})}\) time in polynomial
space. This includes the case in which a linear number of real
physical wires have been separated algebraically.

For a proof, split the paths and cycles at intervals of
\(\Theta(\sqrt M)\) ports, and batch short components as in Section 5.
There are \(O(\sqrt M)\) extra bits across the cuts and
\(O(\sqrt M)\) bins. Fixing the designated wires leaves ordinary
bounded-size transfer products within each path. Any designated wire
entirely inside a bin can also be summed by enumerating its values,
at cost \(2^{O(\sqrt M)}\) per bin entry. One may reduce every entry
modulo \(2^{M+1}\) after the small region computations, since the
final count on occurring variables is below that modulus. For repeated
regroupings keep the initial regions disjoint and merge only sets of
total original size \(O(\log M)\), or check that integer entries stay
of polynomial bit length and that the total port count stays linear.
Digit reduction and the same source theorem now give the claim.
With \(k=0\), arbitrary components of bounded transfer dimension
can instead be multiplied directly. The unrestricted second returns
of Theorem 4 meet this test: separate their output unary, absorb
each unary into its target, and merge local matched blocks. No
search guarantee on general SAT wiring is implied.

## 9. Full precision even when every remaining wire is displaced

**Theorem 6.** In (8) set \(\sigma=\pi^{-1}\) and
\[
   d=\#\{j:\sigma\rho(j)\ne\rho\sigma(j)\}.
\]
There is a deterministic polynomial-space algorithm with exponent
\[
 O\left(\frac{n\log(2s)/s+d s+n^{7/8}}{\sqrt{\log n}}\right)
                                                               \tag{12}
\]
for any \(2\le s\le n^{1/8}\), with constant-size SAT returns.
The target time follows with \(s=\lceil R^{1/20}\log R\rceil\)
and \(d=O(n/(R^{1/10}\log R))\). This allows \(\tau\) arbitrary
and **all** first returns displaced. For instance two different
coordinate translations on a square torus commute. The local
arithmetic can vary by site.

**Proof.** Sum \(y_j\) in (8) and place that factor at site \(j\),
using variables at \(j,\sigma j,\rho j\). Build an undirected
multigraph with one edge for each of the two forward maps per site.
Remove from this graph the set
\[
  D=\{\rho^b v: |b|\le s+1,\quad
                            \sigma\rho v\ne\rho\sigma v\}.
\]
Isolate these sites as singletons, charging their incident edges
at most \(4|D|=O(ds)\). At any remaining site \(x\), every
walk of length \(\le s\) ends at \(\rho^b\sigma^a x\) for some
\(|a|,|b|\le s\), **in the induced graph after deletion**.
To see this, suppose the current vertex is \(z=\rho^b\sigma^a x\).
For a forward step \(\sigma\), all squares along the segment from
\(z\) to \(\rho^{-b}z\) are good: a bad square there would put
\(z\) in \(D\). Thus \(\rho^{-b}\sigma z=\sigma\rho^{-b}z\).
For a backward step let \(z'=\sigma^{-1}z\). This new vertex is
also outside \(D\), so the same identity at \(z'\) gives
\(\rho^{-b}z=\sigma\rho^{-b}z'\). These update \(a\) by one
in the required direction. The auxiliary column segments need
not be paths in the remaining graph; only their squares must commute.
Advancing by either \(\rho\) step is immediate. This proves the
claim by induction. Coincident forms only reduce ball sizes.

Repeatedly choose a remaining site and compute its successive balls
in the graph induced on unassigned sites. Since
\(|B_s|\le(2s+1)^2\) and \(|B_0|=1\), some \(0\le j<s\) has
\(|B_{j+1}|\le(2s+1)^{2/s}|B_j|\). Remove \(B_j\) as a cluster,
charging at most \(4(|B_{j+1}|-|B_j|)\) crossing edges. Thus the
total crossed occurrences are \(O(n\log(2s)/s+ds)\).
This is a polynomial-time procedure; the radius can be chosen
by minimizing the growth ratio over the tested radii. Every cluster
has \(O(s^2)\) sites.

Pack entire clusters into \(O(\sqrt n)\) bins of size \(O(\sqrt n)\).
For every crossed occurrence share its actual Boolean value between
the two bins, enforcing all equalities at the site of origin.
The remaining internal assignments cost \(2^{O(\sqrt n)}\) per bin
entry. The digit argument of Section 5 now proves (12), padding
the source scale to at least \(n^{7/8}\) to absorb bin and digit
overheads. In particular neither independence of the three matchings
nor absence of short cycles is needed. For \(d=0\), taking
\(s=\lfloor n^{1/8}\rfloor\) already gives the stronger exponent
\(O(n^{7/8}\sqrt{\log n})\). The unresolved case includes independent
matchings with a linear number of failed squares and no other small
boundary certificate.

## Reproduction

Run `python -B experiments/boundary_cycles.py` from the research directory.
The [integer record](../results/boundary_cycles_strip.json) includes the
two SAT transfers, all four independent probe rows, all 256 probe
closures for \(n=2\), diagonal costs of the middle matrix through
\(n=7\) and the physical boundary through \(n=4\), 52 direct
physical-versus-reduced contractions, 18 connected-log tests, and
ten ball decompositions on tori with and without a local swap.
For comparison the script also runs the larger square exclusion
\(\{\sigma^a\rho^b v: |a|,|b|\le s+1,\ v\text{ bad}\}\)
with the same radii and growth-ratio test. The strip is a subset
of the square. At \(71\times73,s=17\) with the swap, the isolated
counts are 111 versus 1443 and the cut counts 1369 versus 3724.
The finite checks enumerate connected subsets directly, and check
all coefficients through the chosen truncation. The complexity
estimates for the large Boolean contractions use the local
[source snapshot](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
and the digit argument in joint contraction. They are not timing
measurements or new Lean declarations.
