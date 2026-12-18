# A long physical read with exact cancellation and live interior ports

Use the six-variable sites, label convention and response \(K\) in
[Closed reads](closed-reads.md). The stationary path follows the written
order. Let \(P_{(a,y),(z,x)}=K(a,z;y,x)\). All sites used in the
examples have full open rank four. A pair \([i,j]\) means **both**
sites read the other's export, so its stationary matrix is
\[
 C[i,j]=\sum_{v,w}K_i(v,w)K_j(w,v)
       =(P_iP_j)_{00}+(P_iP_j)_{11}
\]
using two by two blocks. This uses both matching edges and leaves
the stationary endpoints free. An outer pair \(L,R\) is different:
\(R\) reads \(L\)'s export, leaving the input of \(L\) and export
of \(R\) free. With stationary middle \(Z\), its exact response is
\[
 T_{az}(Z)=\sum_{w=0,1}K_L(a,w)Z K_R(w,z).
\]
The read \(w\) jumps over the entire middle. Use the unimodular
stationary basis with columns \((1,1)^t,(1,0)^t\). Below a triple
\((g,h,c)\) specifies an upper triangular response with diagonals
\[
      (1+z)(g+(h-g)f),\qquad c(1-z),                         \tag{1}
\]
where \(f\) replaces the binary input \(a\) by affine extension.

## 1. Unbounded length without a singular middle

Fix \(L=(63,25), R=(8,56)\). In path order put one \(X\) then \(n\)
copies of \(Y\) between them, with
\[
 X=C[(0,0),(23,1)]=\begin{pmatrix}399&534\\547&719\end{pmatrix},
 \quad Y=C[(0,24),(25,0)]=\begin{pmatrix}467&618\\412&544\end{pmatrix}.
\]
There are \(4+2n\) sites. The middle \(XY^n\) has determinant
\((-5217)(-568)^n\ne0\). Direct multiplication for \(Z=X,XY\)
gives the following data. The last column is the lower-left entry
of the \(w=0\) term at \(z=0\), for either input. For \(z=1\)
it doubles. In each case \(w=1\) contributes its exact negative.

| \(n\) | \(g_n\) | \(h_n\) | \(c_n\) | \(w=0,z=0\) |
|---|---:|---:|---:|---:|
| 0 | 219950 | 326780 | -999 | -23882 |
| 1 | 222494384 | 330559280 | -1012320 | -24158816 |

Since \(Y^2=1011Y+568 I\), **each column** and each full matrix
entry satisfies
\[
 b_{n+2}=1011b_{n+1}+568b_n .
\]
This proves (1) for every \(n\ge0\) and shows that both terms in the
cancellation stay nonzero. In particular no stationary direction
is lost in the middle. Its allowed matrices lie in a fixed linear
space of dimension two, since \(X\) is invertible and \(Y\) is
nonscalar. This is how the construction avoids the independent
four-dimensional hypothesis in [Reverse reads](reverse-reads.md).

For a single stationary ring of these units, **any** bijection
between external reads and exports gives at the counting point
\[
            \#F=\prod_i(g_{n_i}+2h_{n_i})+\prod_i c_{n_i}.       \tag{2}
\]
Indeed the trace of upper triangular products retains the two
diagonal products, and summation over each export in the first
product supplies \(g+2h\) at its reader. The second forces all
exports zero. For lengths \(n=0,1\) together this is 771845754021120.

## 2. One long read over arbitrarily many live ports

Now take \(L=(6,9)\) with the same \(R\). Use
\[
 B=C[(36,0),(8,17)]=\binom{13}{18}(32,37),\qquad
 D=C[(11,26),(38,11)]=\binom{69}{76}(7,6).
\]
Inside the long read put \(p\ge1\) consecutive segments \(B K_j D\).
Each \(K_j\) is a free six-variable site with **both** matching
ports still available. In the stationary direction the product is
\[
 Z=199^{p-1}\binom{13}{18}(7,6)\prod_{j=1}^p Q_j(a_j,z_j),
 \qquad Q_j(a,z)=(32,37)K_j(a,z)\binom{69}{76}.              \tag{3}
\]
This follows from \((7,6)(13,18)^t=199\). Substituting the outer
product alone for \(Z\) gives (1) with \((53320,83328,-195)\).
At \(z=0\) the two lower-left contributions are \(-4464,4464\)
for either input, and both double for \(z=1\). Thus the scalar
factor in (3) multiplies the entire transformed response. As a
check, \(K_j\) of type \((63,25)\) gives
\[
 Q_j=\begin{pmatrix}44678&54665\\74210&74675\end{pmatrix},
 \qquad \det Q_j=-720360000 .
\]
The surviving input and export are genuinely coupled. They can be
connected to other units or the outer ports by **any** matching.
No self-read within a site is required. Each pair uses disjoint
sites, and the remaining ports form two equally large lists, so
matching them preserves the original cubic condition. The three
variables in each clause remain distinct as in the six-variable
construction. A unit with \(p\) interior sites has \(5p+2\) sites
and \(p+1\) external reads. Thus a single arbitrarily long jump
can coexist with a positive density of such reads.

## 3. Total sum and a smaller dense-packet exponent

Use either type of unit on each stationary ring. Close all specified
inner edges exactly **before choosing the deformation**. Assign one
bit per ring to select the diagonal, and retain the factors in (3)
for both choices. For a ring consisting of one unit, sum its two
diagonals locally, removing that bit. Write \(h_*\) for the number
of rings with at least two units. There are \(m\) residual input and
export pairs, one for each outer unit and each live interior site.
For each choice of the \(h_*\) bits the remaining expression, up
to the known powers of 199, is exactly
\[
 \sum_{z\in\{0,1\}^m}\prod_i F_i(f_i,z_i),                      \tag{4}
\]
where \(F_i\) is the selected diagonal, sum of diagonals, or \(Q_i\).
Each is affine in its first argument. All the identities hold over
a commutative ring, including simultaneous reads from the same word.

**Counting point.** Put \(f_i=z_{\pi i}\). Compute (4) by the
trace of the product with entries \(F_i(z_{\pi i},z_i)\) in
successor order on each cycle of \(\pi\), with row \(z_i\), column
\(z_{\pi i}\). Multiply the traces. The time is \(2^{h_*}\mathrm{poly}(M)\).
For a single ring of the second type this is polynomial for arbitrary
interior signs and arbitrary remaining matching. Multiple stationary
rings can still interact through the same cycles.

**Dense reads.** There is a deterministic packing of the residual
matching with time \(2^{h_*+L}\mathrm{poly}(M)\) and polynomial
space at polynomial precision, under the parameters below. This
also improves the \(O(\sqrt m)\) batching term of [Ring responses,
Theorem 2b](ring-response.md) to \(L\) for its fixed-path subproblem.
No rank-one condition on \(F_i\) is used. The packing must be chosen
on the reduced problem. Already prescribed arbitrary dense packets
need not have the structure used here.

For each long matching cycle, take consecutive packets of at most
\(L\) **edges**. For a packet with edges
\(i_0\to i_1\to\cdots\to i_b\), fix just the entering bit
\(z_{i_0}=x\) and leaving bit \(z_{i_b}=y\). Compute the matrix
\[
 U_{xy}=\sum_{z_{i_1},\ldots,z_{i_{b-1}}}
 \prod_{\ell=0}^{b-1}F_{i_\ell}
 \left(\sum_{j=1}^b W_{\ell j}(T)z_{i_j},z_{i_\ell}\right),
\]
where the subscripts of \(W\) denote the actual occupied slots.
When a packet wraps a whole cycle the endpoints are separate copies
until taking the trace. Each interior bit is summed once, and the
same column word feeds every row. Multiply matrices along the
cycle and take the trace, summing the intermediate shared bits.
Packets containing only whole short cycles give a scalar by joint
enumeration of their at most \(L\) variables, even with dense mixing
between those cycles. Every packet costs \(O(2^L)\) polynomial-time
operations. A common \(T\) is used throughout. The degree is at most
\(m(2L-1)\), and no divisions are introduced by the transfer.
The same argument works for every selected path with arbitrary
exceptions and upward steps in Theorem 2b.

**Packing details.** Use \(L=2^a\), \(s=\lceil\sqrt m\rceil\),
\(L=o(s)\), \(r^a s=o(m)\), as in that theorem, for instance
\(m=\Theta(M)\) under the [cycle parameters](cycle-pins.md).
Partition cycles of size at least \(L\) into segments of at most \(s\)
edges. For cycles larger than \(s\), isolate the final edge of each
segment as a singleton crossing. Assign a common full word to all
vertices indexed by the tails of a segment. Make packets greedily
on consecutive noncrossing edges of each segment. Bundle whole
short cycles by next fit up to \(L\) and give each bundle a common
word. Assign all these words to least-loaded bins among the \(r^a\)
words. Each bin receives at most \(m/r^a+s\) vertices. Thus a given
symbol in a given coordinate has at most \((m+o(m))/r\) real ports
on either shore. All internal packets are diagonal in every
coordinate. Each singleton uses the slot whose bits record the
orientation wherever its endpoints differ, leaving holes elsewhere.

If \(m_0\) edges belong to short cycles, the short packets number at
most \(2m_0/L+1\) since consecutive loads sum to more than \(L\).
For cycles between \(L\) and \(s\) the ceiling costs at most twice
the volume divided by \(L\). For larger cycles there are at most
\(2m/s\) segments, each costing at most its length divided by \(L\)
plus two packets. Total packets are at most \(2m/L+4m/s+1\le3m/L\)
for all sufficiently large admissible sizes. This verifies the three
requirements of the packing lemma in the [local source](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).
The algorithm does not guess the \(O(m/s)\) crossing values. Each
crossing is itself a one-edge transfer. Only the symbol assignment
uses \(s\). The improved bound applies to this reduced geometry.

## 4. Checks

Run the following from the research directory with Python and NumPy.

~~~powershell
python -B experiments/long_reads.py
python -B experiments/packet_trace.py
~~~

The [physical checker](../experiments/long_reads.py) computes all
open determinants, verifies both recurrences through \(n=100\)
and compares the reduced result to direct enumeration of every
physical export in 12 cases, including two interior sites under one
read. The [records](../results/long_reads.json) include all matrices
of the outer test at the two base lengths and the rank-one middle.
The three choices are the counting point and two fully dense
specializations \(T=17,-13\) at \(L=8\), modulo \(2^{112}\).
The [packet checker](../experiments/packet_trace.py) independently
compares the packet trace and unrestricted enumeration of (4) on
21 tests at \(L=4\), nine with distinct labels across a cut.
It includes a closed single packet, bundled short cycles, multiple
long cycles and singleton crossings. See the [output](../results/packet_trace.json).
Small tests check the arithmetic. The asymptotic load proof above
uses the stated size assumptions. No Lean verification is claimed.
