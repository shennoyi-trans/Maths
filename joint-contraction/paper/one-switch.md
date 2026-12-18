# One reference bit at any interior density

This is a companion to [ring responses](ring-response.md) using the
polynomial at the counting point in [cycle pins, (17)](cycle-pins.md).
All coefficients and prefix queries below are integers.

For a simple cubic signed formula with inputs \(i,\tau i,\pi i\)
and forbidden triples \((a_i,b_i,c_i)\) let
\[
 Z_r(w)=\sum_X\prod_i
 \left(1-[X_i=a_i][X_{\tau i}=b_i]
             ((1-w)[r_{\pi i}=c_i]+w[X_{\pi i}=c_i])\right).
\]
In the forward direction \(a=r=0\). Reversing one stationary
two-cycle uses the old successor as first input on that cycle, with
reference equal to its forbidden bit. We keep physical indices fixed
when comparing the two polynomials. Write
\[
 D_j=\sum_{\ell\le j}[w^\ell](Z_{\rm rev}-Z_{\rm fwd})
     =[w^j]\frac{Z_{\rm rev}-Z_{\rm fwd}}{1-w}.
\]

**Theorem.** Let \(F\) be any connected simple cubic formula with
\(N\) variables. Put \(d=4N+7\). For every \(q\ge0\) and
\(d\le j\le d+4q\), at most \(\binom{q+4}4\) queries for \(D_j\)
suffice to compute \(\#F\) by polynomial-time integer arithmetic
in \(N+q\). Every query uses a connected simple cubic graph on
\(n=8N+16+8q\) variables with the same wiring. Only the signs vary
between queries. In each query a single physical reference bit changes.
In the forward orientation all matching orbits are transpositions.
The degrees of the two polynomials are exactly \(n/2,n/2-1\).

In particular fix a rational \(0<\alpha<1/2\). Choose
\(q=\lceil d/(4\alpha)\rceil\) and \(j=\lfloor\alpha n\rfloor\).
Then \(j\ge d\) and \(j\le n/2-1=d+4q\), and both endpoints
are a linear distance away for large \(N\). This includes
\(\alpha=1/4\). A uniform improvement on these single-bit queries
at a fixed such density would give the same asymptotic exponent
for the original inputs. This is a reduction, with no running-time
lower bound assumed.

## An open four-site transfer

Take matching permutation \((02)(13)\) in every block, and
stationary arcs \(0\to1\to2\to3\to x\), with incoming variable
\(y=X_0\). Here \(x\) is the incoming variable of the next block.
For the switch only use \(0\leftrightarrow1\) and
\(2\to3\to x\), with \(y=X_2\). Use integers to denote sign
words, least significant bit first. Put
\[
 A=(b,c)=(9,15),\quad B=(4,0),\quad S=(13,0),
 \qquad C_k=(0,k)\quad(0\le k\le4).
\]
Sum the internal variables with \(y,x\) fixed. The matrices are
\[
 A=\binom11(8-3w,\ 8-5w+w^2),\quad
 B=\begin{pmatrix}1+3w&3+2w\\2+3w+w^2&5+w+w^2\end{pmatrix},
\]
\[
 S_0=\begin{pmatrix}2+2w&3w\\4+3w&2+3w+w^2\end{pmatrix},\quad
 S_1=\begin{pmatrix}2+2w&2+w\\4+3w&4+2w\end{pmatrix}.
\]
To verify each entry sum over the three unspecified bits. Use factor
one when the first two inputs do not match. On a match use \(wX_{i\oplus2}\)
for \(c_i=0\) and \(1-wX_{i\oplus2}\) otherwise, with the only
change in \(S_1\) at row 3, to \(1-w+wX_1\). Indeed reversing
the two-cycle interchanges the first two roles there. Its forbidden
successor bits are \(1,0\), so only the reference of \(X_1\) changes.

## Connection to the arbitrary input

Use the two-site copy construction of [Theorem 11](cycle-pins.md)
with a perfect matching of the input. For each logical vertex make two pairs
\((T_0,F_0),(T_1,F_1)\) of matching partners. Put stationary arcs
between the two F sites in both directions with \(b=0\). Every
variable sends both triggers to its matched clause. Each clause sends
its two triggers to its other two variables. Assign the two incoming
arcs at each vertex to its two triggers, in either order. On a
variable the triggered phase means its matched literal is satisfied.
On a clause it means the auxiliary phase is one. Outgoing variable
arcs have \(b=1\). For each outgoing clause arc require the target
trigger to be off when its literal is satisfied in the triggered
phase (\(b=1\)), and on otherwise (\(b=0\)). Set \(c=1\) on
one trigger per clause only.

At degree \(4N\) one site per pair must take the slope. Indeed a
slope pins its own variable to zero and its partner to one. The
F arcs force equality of the two copies. A selected trigger requires
the target physical bit to equal \(b\). The nonselected sites
contribute one. Each selected clause phase has weight minus one
and is allowed exactly when the clause is unsatisfied. Its phase
sum cancels in that case. Thus the top coefficient is \(\#F\).

Cut one of the two duplicate trigger arcs from one chosen variable
to its matched clause. Keep its tail sign \(b=1\) and insert the chain
\[
             B\,S_e\,(A C_{k_1})\cdots(A C_{k_q})\,A B,
                    \quad e=0,1,                              \tag{1}
\]
between its ends. All new stationary heads are used once. Each
block has three distinct inputs per clause, and the interior
two-cycle of the switch is connected through the matching pairs.
Connectivity of the base formula is retained. Both F arcs at
every logical vertex stay intact.

First take \(q=0\). The leading matrix of \(B\) is
\(\binom01(1,1)\), while that of \(A\) is \(\binom11(0,1)\).
The leading matrices of \(BS_0AB,BS_1AB\) have degrees 8 and 7
and values \(\binom01(1,1)\) and \(8\binom01(1,1)\).
This uses the sum of the four leading-order entries of the switch,
one and eight. Consequently the new head of the cut arc is one
and the old target bit is unrestricted by the chain at that order.
The cut tail now passes its test automatically if selected.
Since the F arcs still force equality at both ends, the duplicate
trigger arc imposes exactly the old requirement. Cutting an F arc
instead would destroy this argument. Thus the two leading
coefficients are \(\#F,8\#F\). They are nonzero since the input has
a satisfying assignment obtained by satisfying its matched literals.
Writing \(H=(Z_1-Z_0)/(1-w)\) for the base with \(q=0\), we have
\(\deg H=d\) and \([w^d]H=\#F\).

## Moving the query to the interior

Let \(F_k=(8-3w,8-5w+w^2)C_k(1,1)^t\). Inserting \(A C_k\)
immediately before another \(A\) multiplies the **entire** matrix
by \(F_k\). Thus the prefix query is the coefficient at \(j\)
of \(H\prod F_{k_i}\). The rows below are the coefficients of the
five choices in increasing powers of \(w\), obtained by the
three-bit sums above.
\[
 V=\begin{pmatrix}
104&9&-16&-1&1\\128&-32&-4&-1&1\\120&-25&1&-4&1\\
160&-104&25&-4&1\\120&1&-29&8&-1
\end{pmatrix}.
\]
In particular every multiplier has degree four, so both degrees
in the theorem follow. Integer elimination gives \(\det V=4160\)
and \(U=1040 V^{-1}\) integral. The certificate in the linked
results checks \(UV=1040 I\) entry by entry. Write
\(j-d=t_1+\cdots+t_q\) with \(0\le t_i\le4\).
Use the coefficients of the homogeneous product
\[
                \prod_i\sum_{k=0}^4 U_{t_i,k}X_k
\]
as multipliers of queries, one per histogram of the five block
choices. Indeed replacing \(X_k\) by \(F_k\) gives
\(1040^q w^{j-d}\). The query combination is \(1040^q\#F\).
Divide exactly over the integers. Polynomial multiplication in
five variables and all queried answers have polynomial bit costs.
If using residues, the multiplier costs \(4q\) extra binary places
before division as \(1040=2^4\cdot65\). No claim is made for a
fixed insufficient precision. This proves the theorem.

There is also a shorter check on pure padding. For a stationary
path on six sites, matching permutation \((2,0,1,5,3,4)\) in
one-line notation, \(b=2,c=19\), the open transfer is
\[
 T=\binom11(10+6w-w^2,\ 20-6w+w^2),\qquad T^2=30T.
\]
This alone leaves a potential artificial degree cap. The five
choices above keep the full degree in every forward query.

## Checks and scope

Run the [script](../experiments/one_switch.py) with Python from
the research root. The [results](../results/one_switch.json)
contain the matrices, integer inverse certificate and full prefix
lists. Direct truth-table variable elimination verifies both
orientations for five base inputs and 55 padded pairs, comparing
every coefficient. It checks physical clause equality after
reindexing. The three-variable sign word 73 has count five.
At \(q=3\) all 35 histograms give 64-variable instances and
recover five at **each** index 19 through 31, using a separate
linear combination for each index.

The padding identities use the counting point. If instead the
whole block is placed on the first slots of a length-eight
packet and its slopes use the Cauchy reads at \(T=17\), the
linear coefficient of the determinant is \(373946144000\)
for \(A\) and \(22226423934000/7\) for the six-site block.
See the [exact check](../results/ring_response.json).
This is why the companion construction keeps private edges
stationary and triangularizes with the exported bit still open.
