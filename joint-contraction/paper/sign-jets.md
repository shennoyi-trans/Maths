# Sign dependence in the merged top coefficient

Research note, 15 December 2026. Mathematical proofs and finite
verification. The [top annulus note](top-annulus.md) defines
the original rational deformation and its merged coefficient.
Here the question is whether the single coefficient can be obtained
from a shorter initial segment using the SAT vertex constraints.

## 1. A cancellation before coefficient extraction

Write \(d=L/2\), \(z=T/d-1\). A cell is a packet position modulo
\(d\). Call the slots of a two-port cell lower and upper in order
of increasing address. Let \(m\) be the number of such cells, \(s\)
the number of cycles of the graph of cells joined by Eq2 columns.
Let \(C(z)=z^m(2+z)^mG(d(1+z))\), with the same convention for
singleton cells as in the top annulus note. All series are over
the two-local rationals or their finite binary quotients.

**Proposition 1.** At precision \(p\le s\), in the target
\([z^{2m-1}]C(z)/(1+z)\) one may delete **all** interactions
between different cells. Each retained entry uses just the diagonal
or its opposite slot. This also holds for the alternating sum through
degree \(2m-s+p-1\) for arbitrary \(p\).

Indeed, use the same per-cell diagonal and opposite entries in
the unscaled rational kernel, and zero between cells. At \(T=0\)
the kernel is the identity. In the cycle proof a row and a pair
of columns in a different cell now give two zeros, while the
same-cell valuation estimate is unchanged. Thus both kernels
satisfy Theorem 5 of the top annulus note with the same \(m,s\).
They yield the same value at \(z=-1\), including the factor
\((-1)^m\), and the same truncation guarantee. This proves the
claim after summing all terms. Earlier coefficients can change.
In fact retaining or deleting interactions independently for each
ordered row and **whole source cell** works by the same argument.

For a paired lower input bit \(x\) and upper bit \(y\), the
remaining linear forms and affine scales are
\[
        v=y+z(x+y),\quad \lambda_v=z,\qquad
        u=x+2y+z(x+y),\quad \lambda_u=2+z .
\]
An output one contributes the form and an output zero the scale
minus the form. At a trivalent equality with three lower slots
the summed row tensor has the exact form
\[
 \prod_i v_i+\prod_i(z-v_i)
 =z\left(z^2-z\sum_i v_i+\sum_{i<j}v_i v_j\right).
 \tag{1}
\]
The same identity holds before deletion, with the full \(v_i\).
In particular the leading zero is exact at every precision,
without dividing by two. The upper version has factor \(2+z\).

## 2. Orientation on three-regular inputs

Consider \(N\) variables and \(N\) ternary clauses, each variable
occurring three times, with no repeated variable in a clause. The
subdivided network has \(M=6N\) real slots and \(3N\) Eq2 columns.
Each column has one clause end and one variable end. If every
variable end occupies a paired lower slot and every clause end a
paired upper slot, call the layout fully oriented. This is a condition
on the supplied wiring, not an assumption about its signs.

There is a deterministic polynomial-time construction with all
but \(O(M^{35/64})\) columns in fully oriented disjoint triangles.
Use the triple labels in Section 4 of the top annulus note,
orient each column from clause to variable, and keep that orbit
matching. Each triangle adjacency joins a variable port to a
clause port. To prescribe which slot is lower, take equal numbers
of packets with the two high-bit conventions. Use a common
height rounded up to a multiple of \(2L\) containing at least twice
the largest load in either role at any ordered label pair.
For every ordered class half its positions are lower and half
upper. Opposite slots still exchange just the high symbols. Thus
all requests fit, including self-partner classes, and unused
incidences can be placed on their prescribed side. To see the
height bound directly, each role load is a sum of \(F\) triple
counts with mean \(M/(2F^2)\) and error at most \(\sqrt{12MF}\)
by Cauchy–Schwarz. Here \(F=r^a\le M^{1/32}\), so the padded
mass is \(M+o(M)\) and the standard collision bound still holds.

At most \(O(M^{35/64})\) variables can lose a paired lower slot.
Consequently at least \(N-O(M^{35/64})\) exact powers of \(z\)
can be removed by (1). This does not make the remaining target
degree sublinear. In particular the number of triangles by itself
need not reach precision \(N+1\) in this construction. Proposition 1
allows the longer truncation if necessary.

For the fully oriented case let
\(D(z)=C(z)/z^N\). For a variable with an unpaired port in the
nearly oriented case skip its division, writing \(f\) for the
number of divisions. Thus \(f=N\) in the fully oriented case.

## 3. Joint differences in literal signs

Write \(b_e=0,1\) for the sign of a clause port, positive first.
The clause factor with scales \(\lambda_e\) is
\[
 \prod_e\lambda_e-\prod_e\big((1-b_e)(\lambda_e-u_e)+b_e u_e\big).
\]
Every sign difference introduces \(2u_e-\lambda_e\) up to sign.
For a paired clause port this belongs to the ideal \((2,z)\),
including the off-cell terms. For a subset \(S\) of distinct
paired signs write \(\Delta_S\) for the iterated difference
from zero to one, all other signs fixed. There is no factorial.

**Theorem 2.** For \(j\ge0\), on any of the above layouts,
\[
 v_2(\Delta_S [z^j]D)\ge\max(0,|S|-j).                        \tag{2}
\]
The same holds with \(D/(1+z)\). In fact
\(\Delta_S D\in(2,z)^{|S|}\) by the disjoint sign occurrences
and (1). Taking a coefficient proves (2). Thus modulo two the
\(j\)-th coefficient after division depends polynomially on the
paired signs with multilinear degree at most \(j\).

For the actual count \(Z\), select any two of the three occurrences
per variable as \(S\). At an assignment of the underlying Boolean
variables each differentiated unsatisfied-literal indicator is
\(\pm1\). Modulo two, in the product over clauses touched by \(S\)
the only remaining factors are the unsatisfied-literal indicators
at the unselected ports. An untouched clause still contributes its
OR. Each variable appears exactly once in those remaining factors.
The sum is therefore odd: a remaining single literal indicator
has one accepted value, and an untouched clause accepts seven triples.
It follows that
\[
                     \Delta_S Z=1\pmod2 .                      \tag{3}
\]
More generally, any sign set of size greater than \(2N\) removes
every occurrence of some variable and gives even sum. Hence
the binary sign degree of \(Z\) is exactly \(2N\).

If \(b\) clause ports are singletons, at least \(2N-b\) of the
chosen differences use paired ports. Apply (2) to these and take
the remaining differences afterwards. **Every sign-independent
affine linear formula** recovering \(Z\) at any binary precision
from the initial coefficients of \(C\) must read a degree at
least \(f+2N-b\). This holds for both kernels, the divided series
with the obvious index shift, and their quotients by \(1+z\).
On the constructed family the cutoff is at least
\(3N-O(M^{35/64})=M/2-o(M)\). Coefficients in the formula must
be two-adically integral. If a common division by \(2^h\) is allowed,
the barrier decreases by at most \(h\), by (2) and (3).

This is a recovery restriction for a layout fixed independently of
the signs. It leaves algorithms using signs directly, nonlinear
postprocessing, later windows or other inputs free to operate.

## 4. A determinant for the entire highest sign degree

Now assume full orientation. Work in \(\mathbb F_2[z]\). Each
occurrence indexes one independent column bit \(X_i\). Let
\(\sigma(i)\) be the upper occurrence paired with lower \(i\),
\((P X)_i=X_{\sigma(i)}\), and put \(w=1+z\). The two lists
of forms, in occurrence order, have matrices
\[
             V=zI+wP,\qquad U=zI+wP^{-1}.
\]
This works for either kernel since the other entries vanish modulo
two. Let \(D_0\) have rows \(e_i+e_k,e_j+e_k\) for each variable
with occurrences \(i,j,k\). Let \(H\) copy a variable value to
its three occurrences, so \(\ker D_0=\operatorname{im} H\).
Subscripts on matrices below select rows.

**Theorem 3.** As a multilinear polynomial of the signs, \(C(z)\)
has degree at most \(2N\). Its entire degree-\(2N\) component is
\[
 z^{3N}\sum_{|J|=N}\det\begin{pmatrix}D_0 V\\ U_J\end{pmatrix}
                          \prod_{i\notin J} b_i .                \tag{4}
\]
In particular this whole component at specified signs is computable
in polynomial time, for every paired permutation.

Indeed the sum over the Boolean cube of \(3N\) independent column
bits extracts exactly their full squarefree monomial. After taking
out \(z^N\), the equality factors have total column degree at most
\(2N\). A clause contributes \(z^3+\prod_i(u_i+z+zb_i)\).
Every selected sign removes one possible column factor. At \(2N\)
selected signs we must take the quadratic part of every equality
and every remaining column factor, even in untouched clauses.
The quadratic part \(v_i v_j+v_i v_k+v_j v_k\) can be replaced
by \((v_i+v_k)(v_j+v_k)\) because their difference is a square
and loses column degree on the Boolean cube. In a product of
exactly \(3N\) linear forms the coefficient sought is the permanent,
equal to the determinant in this field. This proves (4).

For evaluation, stack \(A=(D_0V;U)\), let \(B\) be the set of
negative signs, and put weight \(t\) on all first \(2N\) rows
and all upper rows outside \(B\), weight one elsewhere. If there
are \(k\) weighted rows, then
\[
 [t^k]\det(A^{\mathsf T}\operatorname{diag}(\text{weights})A)
\]
is the **square** of the sum in (4) before the \(z^{3N}\) factor.
By Cauchy–Binet it selects exactly those minors including all
mandatory rows. Halve the even exponents of \(z\) to recover the
sum. Both polynomial degrees are linear, so division-free determinant
algorithms suffice. At \(z=1\) this layer simplifies further to
\(\prod_v(b_i b_j+b_i b_k+b_j b_k)\), by the transversal condition
in Section 3.

## 5. A sharp obstruction up to two orders

For infinitely many growing legal instances we can independently
probe almost the entire last third of the coefficient range.
Index variables by \(\mathbb Z/N\) with \(N\) a power of two,
\(N\ge4\). Triangle \(i\) cycles three distinct occurrences
of variables \(i,i+1,i+2\) in that order. Every variable occurs
three times. Clause grouping is arbitrary subject to Section 2.
Here \(m=3N,\ s=N\). Write \(Q=1+z+z^2\).

**Theorem 4.** With this single wiring, the binary linear span of
the degree-\(2N\) sign coefficients of \(C\) is exactly
\[
             z^{3N} Q\cdot\mathbb F_2[z]_{\le 2N-2}.           \tag{5}
\]
For any \(N\times 3N\) binary matrix \(R\), take the linear
combination of (4)'s coefficient polynomials with weights
\(\det R_{:,J}\). By multilinearity it is
\[
 z^{3N}\det\begin{pmatrix}D_0 V\\ R U\end{pmatrix}
  =z^{3N}\det\big(zRH+wRPH+zwRP^2H\big).                       \tag{6}
\]
To see this, work temporarily over the rational function field.
Factor out \(V\) on the right. Its determinant is \(Q^N\) since
each triangle contributes \(z^3+w^3=Q\), and direct multiplication
gives \(UV^{-1}=(zI+wP+zwP^2)/Q\). Completing the difference rows
by one coordinate per variable shows
\(\det(D_0;Y)=\det(YH)\). This cancels all denominators.
The last matrix in (6) sends the all-ones vector to \(Q R\mathbf1\).
Thus its determinant has factor \(Q\) and degree at most \(2N\).
Taking coordinate selectors for \(R\) proves inclusion in (5).

For the reverse inclusion the columns of \((H,PH,P^2H)\) have
only the two unavoidable dependencies equating the three images
of the all-ones vector. Here is a direct proof. Suppose
\(H\alpha+PH\beta+P^2H\gamma=0\). Summing on each triangle shows
that \(d=\alpha+\beta+\gamma\) satisfies
\(d_i+d_{i+1}+d_{i+2}=0\). This has period three, hence is
constant and zero. Substitute \(\gamma=\alpha+\beta\) in the
first two equations of triangle \(i\). Writing
\(a_i=\alpha_i+\alpha_{i+1}, b_i=\beta_i+\beta_{i+1}\), we get
\[
           a_i+a_{i+1}=b_{i+1},\qquad a_i=b_i+b_{i+1}.
\]
Consequently \(b_i+b_{i+1}+b_{i+2}=0\), so \(b=a=0\).
This proves the claim.

We can therefore prescribe \(RH=I,\ RPH=B_1,\ RP^2H=B_2\)
for **any** two matrices fixing the all-ones vector, by extending
a linear map from the joint column space. Use a basis starting with
that vector. Choose both matrices diagonal there with first entries
one. On each other coordinate choose the two entries to be
\((1,0),(0,0),(0,1)\) to give respectively \(1,z,z^2\) in (6).
Products give \(Qz^j\) for every \(0\le j\le 2N-2\).
This proves equality in (5). The proof only needs \(3\nmid N\).

**Corollary 5.** A fixed two-adically integral affine rule recovering
the count for every signing of this wiring, even just its parity,
from raw coefficients \(C_i\) has weights satisfying
\[
           w_i+w_{i+1}+w_{i+2}=1\pmod2,\qquad
                          3N\le i\le5N-2 .                     \tag{7}
\]
Indeed apply the same combinations of sign coefficients on both
sides. The count is evaluation at \(z=1\) in characteristic two.
Every polynomial \(z^i Q\) evaluates to one. Thus the rule needs
at least \(\lceil(2N-1)/3\rceil\) odd raw weights, and must read
through at least \(5N-2\). The latter prefix bound holds also for
the quotient by \(1+z\), via its triangular coefficient map.
The bound for the divided series drops by \(N\). In comparison,
Theorem 5 of the top annulus note gives a sufficient raw prefix
through \(5N\) at parity. The count of odd weights here concerns
raw coefficients only. A single late quotient coefficient can
already represent a sum of many raw coefficients.

### Exact full inventory for Theorem 4

For every integer \(u\ge1\) take \(N=2^{64u^2}, M=6N\).
The schedule of shift-packing gives exactly \(u\), \(r=2^u\),
\(a=2u,\ F=r^a,\ L=2^a\). Label the cyclic variables by a repeated
de Bruijn sequence of order three on the \(F\) full labels. Such a
cycle is obtained by traversing all triples as edges from their
first to last two letters in an Euler tour. The graph is balanced
and strongly connected. Here \(F^3\mid N\).

Write the three variable labels around each triangle as
\((A_j,h_j)\), \(j\in\mathbb Z/3\), low word first. Put
\(C_*=A_0\oplus A_1\oplus A_2\). Give column \(j\) the full
label \((C_*,h_{j-1})\), and request clause label
\((A_{j-1},h_{j+1})\) at its upper end. Thus the lower of \(j\)
and upper of \(j+1\) are exact partners. For each fixed position
the lower ordered pair \(((A_j,h_j),(C_*,h_{j-1}))\) is uniform
over all \(F^2\) pairs, since every triple is equally frequent.
The upper pairs are their bijective images. In particular every
clause label has \(3N/F\) requests. Sort these by variable and
group positions \(i,i+N/F,i+2N/F\) into one clause, \(0\le i<N/F\).
Each variable occurs at most three times, so every clause has three
distinct variables. This defines an indexed ternary CNF.

The pair collision potential is zero. The height \(6N/F^2\)
is divisible by \(2L\), so there are no blanks or rounding costs.
For each unordered packet type use opposite orientation conventions
in equal numbers of copies. For unequal high symbols this splits
each ordered class equally between lower and upper slots. Equal
high symbols already have this property. Thus every lower request
can be bijected to a lower slot of its class with its designated
partner occupying the opposite slot. All clauses, variables and
Eq2 columns retain their labels at all incidences. In this family
the triangle permutation is fixed before any signs are chosen.

## 6. Computing a band at higher precision

**Theorem 6.** For *any* fully oriented cubic wiring and specified
signs \(b\), substitute \(t b_i\) in place of each sign in the
multilinear extension of \(C\). Given \(0\le h\le N,\ 1\le p\le N+1\),
one can compute **all** sign layers
\[
        [t^j]C(z;tb)\pmod{2^p},\qquad j\ge 2N-h,
\]
through any polynomial degree in \(z\), in time
\[
        2^{O(k\log(2+N/k))}\operatorname{poly}(N),
             \qquad k=h+p .                                   \tag{8}
\]
This works before or after deleting intercell entries. It includes
all the layers above \(2N\) caused by carries. In particular the
same bound computes the contribution of these layers to the signed
count via Proposition 1's alternating sum, using degree \(5N+p-1\)
on the triangle family. The result concerns one end of the **sign**
expansion. The sign layers below \(2N-h\) still have to be computed.

### A small-precision hafnian algorithm

For a symmetric edge-weight matrix on an ordered even vertex set
\(A\), write \(F(A)\) for its unsigned perfect matching sum and
\(P(A)\) for its Pfaffian (upper triangle the same, negatives below).
The coefficients may be in any commutative ring modulo \(2^p\).
We give the needed algorithm explicitly. For an even subset \(S\)
define \(g(S)\) recursively by
\[
 F(S)=\sum_{T\subseteq S,\ |T|\ {\rm even}}
       \epsilon_S(T)\,g(T)P(S\setminus T),\qquad g(\varnothing)=1,
                                                               \tag{9}
\]
where the sign shuffles \(T\) before its complement preserving
the two induced orders. Then \(2^{\lceil |S|/4\rceil}\mid g(S)\).
Indeed a matching contributes to the Pfaffian with the parity
of its crossing number in the linear order. Multiply its signed
weight by \(1-2\) for each crossing, converting it to unsigned
weight. Expand these factors and mark the crossings where \(-2\)
was taken. Let \(T\) consist of the endpoints of edges participating
in at least one marked crossing. The sign of the matching factors
as the two internal signs and \(\epsilon_S(T)\), since whole edges
can be moved past one another with even sign. The complement has
no marked crossings and contributes its Pfaffian. All marks are
internal to \(T\) and at least \(\lceil |T|/4\rceil\) are needed.
This gives (9) and the divisibility by triangular uniqueness.

Thus only \(|T|\le4(p-1)\) are required even for large \(A\).
For these small sets compute \(F,g\) by ordinary subset recurrences,
in \(2^{O(|T|)}\) operations per set. Large complementary Pfaffians
take polynomial time. For clarity, pair the vertices consecutively,
add an indeterminate \(x\) times the block diagonal standard skew
matrix to the given matrix, and eliminate in consecutive pairs at
\(x=\infty\). Equivalently use the standard skew matrix plus
\(y\) times the input modulo \(y^{|A|/2+1}\) and take the highest
retained coefficient. Every pivot has constant term one, so the
usual simultaneous row/column eliminations are valid with geometric
series inversion. This proves the bound (8) for hafnians on \(O(N)\)
vertices, with \(p\) in place of \(k\).

### Reduction of the band to matchings

Keep the factor \(z^N\) from (1) outside. Expand the remaining
variable factor by selecting zero, one or two lower forms, with
coefficients \(z^2,-z,1\) respectively. A clause either contributes
its all-scale term or minus the product of its three port factors
\[
     \lambda_i(1-t b_i)+(2t b_i-1)u_i .
\]
All forms are linear in \(3N\) independent Boolean bits with
integral series coefficients. In a monomial of the expansion let

* \(l\) count lower forms lost from the maximum \(2N\),
* \(c\) count all-scale clauses,
* \(a\) count occurrences of \(2t b_i u_i\),
* \(q\) count column bits omitted altogether and \(e\) count uses
  beyond the first among used columns.

For sign degree \(j\) the number of column factors is at most
\(5N-l-3c-j+a\), and exactly \(3N-q+e\). Summing the monomial
over column bits contributes \(2^q\). Hence surviving terms satisfy
\[
        a+q<p,\qquad l+3c+e\le 2N-j+a+q\le h+p-1.              \tag{10}
\]
In particular \(j>2N+p-1\) vanishes. No division by an even
number will be used.

Enumerate the variables taking fewer than two lower forms, their
local choices, and the all-scale clauses within (10). The other
variables have three port vertices and a private vertex joined
to the three with weight one, ensuring exactly two forms are used.
Exceptional variables have only their chosen port vertices.
Keep all upper port vertices of product clauses. Factor out all
chosen scalar coefficients and signs.

Guess the omitted columns, the repeated columns \(R\) and the set
\(D\) of ports feeding repeated columns. Necessarily
\(|R|\le e,\ |D|=|R|+e\le2e\). Delete these ports and the omitted
and repeated columns. Compute the contribution of \(D\) separately:
in each port's linear form replace column \(i\in R\) by a marker
\(x_i\), others by zero, keeping \(2tb_i-1\) on upper forms.
Multiply, summing coefficients where every marker exponent is at
least two. One may cap each exponent at two during multiplication,
using \(3^{|R|}\) states. This counts each assignment once. Multiply
by \(2^q\) for omitted columns. Impossible guesses contribute zero.

For each remaining column use a mandatory matching vertex connected
to the remaining ports by their form coefficients, again including
\(2tb_i-1\) on upper forms. The private vertices stay mandatory.
The only unmatched ports allowed are upper ports with constant
weight \(\lambda_i(1-tb_i)\). Their number \(b_*\) is fixed by
subtracting the number of remaining columns and private vertices
from the number of remaining ports. Reject impossible sizes.
Add a clique on the upper ports with edge weight the product of
their two constant weights. If \(b_*\) is odd, include one extra
clique vertex of constant weight one. Each legal partial matching
now occurs exactly \((2\lceil b_*/2\rceil-1)!!\) times, with
\((-1)!!=1\). Divide by this odd unit after computing the hafnian.
This accounts for every term satisfying (10). Extra low-degree terms
are discarded at the end, and the explicit factor \(2^a\) already
kills terms with \(a+q\ge p\).

There are constantly many subsets of size \(O(k)\) to guess from
sets of size \(O(N)\), with at most constant local branching per
exception. Their combined cost, the marker computation and (9)
give (8) by the binomial sum bound. The series and polynomial
variables \(z,t\) and the Pfaffian auxiliary variable have polynomial
truncations, so the ring arithmetic has polynomial bit cost.
For instance \(h+p=O(N/((\log N)^{3/5}\log\log N))\) fits a
\(2^{O(N/(\log N)^{3/5})}\) budget **for this band**.

## 7. An exact simplification at the count itself

At the target we can bypass both coefficient extraction and the
hafnian. Let \(E(v)\) be the occurrences of variable \(v\), let
\(A_v\subseteq E(v)\) consist of the occurrences whose clauses
were **not** omitted, and define
\[
 f_A(t)=\prod_{i\in A}t b_i+\prod_{i\in A}(1-t b_i).
\]
By ordinary inclusion-exclusion on unsatisfied clauses, followed
by independent summation over original variables, we have over
the integers
\[
 Z(tb)=\sum_{O\subseteq [N]}(-1)^{N-|O|}
                             \prod_v f_{A_v}(t).                \tag{11}
\]
Here \(O\) is the set of omitted clauses. An empty product is one.
The cubic terms cancel for \(|A|=3\), hence even over the integers
the sign degree of the count is at most \(2N\).

**Theorem 7.** The contribution of the term indexed by \(O\) to
degree \(2N-h\) is divisible by
\[
                         2^{\max(0,3|O|-h)}.                  \tag{12}
\]
Indeed for a local degree \(d\) the coefficient has valuation at
least \(\max(0,d+1-|A|)\). For the four sizes \(0,1,2,3\) this
uses respectively the constant 2, the constant 1, the leading
coefficient \(2b_i b_j\), and integrality. Add the bounds over
variables, using \(\sum_v |A_v|=3N-3|O|\). Thus for the entire
band \(j\ge2N-h\) modulo \(2^p\) it suffices to enumerate at most
\[
           \sum_{i=0}^{\min(N,\lfloor(h+p-1)/3\rfloor)}
                           \binom Ni                            \tag{13}
\]
sets of clauses, with polynomial work for each. The same argument
also requires that at most \(h\) variables lose two or more ports,
since they then have degree zero (in fact at most \(\lfloor h/2\rfloor\)).

For the very top coefficient only sets \(O\) of pairwise
variable-disjoint clauses survive. For all \(b_i=1\) and \(m_j\)
the numbers of such sets of size \(j\), the exact identity is
\[
 [t^{2N}]Z(t\mathbf1)=(-1)^N
          \sum_{j=0}^{\lfloor N/3\rfloor}m_j(-8)^j3^{N-3j}.    \tag{14}
\]
Each covered variable contributes 2 and each uncovered one 3.
The exponent \(3|O|\) in (12) is attained by each such term.
There are also local restrictions on the matching sum. Choose
one zero sign at a variable to forbid
omitting either of its other two clauses, with local top weight
one if uncovered and two if the zero port is removed. Restrictions
at different variables must be intersected.

This describes why the full-precision problem persists. Even in
the highest layer, \(p=N+1\) admits **every** disjoint set in (14).
For the complete count at \(t=1\), partitioning (11) by sign degree
still leaves the middle layers. Computing just the highest layer
at a fixed signing is a different task from extracting the full
count. In particular assigning every literal the same sign in (14)
is a probe of a coefficient, not a restriction on the input signs
in Theorems 6 and 7.

## 8. After normalizing the signs

Complementing any variable in every occurrence is a bijection on
assignments. Choose a majority-positive convention for each variable.
This operation preserves \(Z\) at \(t=1\), but need not preserve the
deformed series or its coefficients. There are now at most \(N\)
negative signs. In particular the band above \(N\) is identically
zero in these coordinates. It is essential to track the location of
the sign layers when using Theorems 6 and 7.

**Theorem 8.** Suppose every variable has exactly one negative port.
Make a graph on clauses, with one edge per variable joining its two
positive clauses. Delete all vertices containing a negative port and
take the induced graph \(G\). Then
\[
               [t^N] Z(tb)=I_G(-1)
                   :=\sum_{S\text{ independent in }G}(-1)^{|S|}.
                                                               \tag{15}
\]
Indeed the coefficient of \(t\) in \(f_{A_v}\) is \(-1\) exactly
when the negative port and at least one positive port are retained.
Thus the omitted clauses in (11) avoid every negative port and
contain no edge. The \(N\) minus signs cancel \((-1)^N\).

**Every simple cubic graph occurs.** For a cubic graph \(G\) on
\(v\) vertices put one variable on each of the \(N=3v/2\) edges.
Create a positive clause on the incident edges of each vertex.
Partition the edges arbitrarily into triples, each forming one
all-negative clause. There are \(v+N/3=N\) clauses and the required
three occurrences of every variable. This construction concerns the
original count, independent of the packet layout. It does not require
the fixed family of Section 5.

There is also an exact expression for **all** layers of this
construction. For \(S\subseteq V(G)\) and a triple \(B\) let
\(k_B(S)\) count its edges internal to \(S\). Sum over whether each
negative clause is omitted in (11). The result is
\[
 Z(tb)=(-1)^N\sum_{S\subseteq V(G)}(-1)^{|S|}
        \prod_B\left((1-t)^{3-k_B(S)}-2^{k_B(S)}\right).        \tag{16}
\]
With the negative clause retained, each internal edge contributes
one and each other edge \(1-t\). Omitting it costs a minus sign
and gives two per internal edge and one otherwise.

Let \(w=1-t\) and define
\[
 A_{abc}=\sum_{S:\,\#\{B:k_B(S)=j\}=(a,b,c)_j,\ j=1,2,3}
                             (-1)^{|S|}.
\]
Then \(A_{000}=I_G(-1)\). With \(d=N/3-a-b-c\), (16) becomes
\[
 (-1)^N\sum_{a,b,c} A_{abc}
 (w^3-1)^d(w^2-2)^a(w-4)^b(-7)^c.                             \tag{17}
\]
Only \(a+2b+3c\le h\) can contribute to the highest \(h+1\)
normalized sign layers. At the actual count \(w=0\), only
\(a+2b<p\) can contribute modulo \(2^p\). The difference is
important: **fully internal triples cost no bit of precision.**
In fact, since \(v\) is even,
\[
                 Z(b)=\sum_{a,b',c} A_{ab'c}2^{a+2b'}7^c .
                                                               \tag{18}
\]
The polynomial number of histogram entries does not bound the
time needed to obtain them. Branching on the small number of
partially internal triples leaves the cases \(k_B=0,3\) coupled
through vertices. At parity a triple requires its three edge
products to be equal. The next question is whether summing this
constraint over the vertices admits an efficient global cancellation.

## 9. Connected pairs hiding a linear band even over the integers

**Theorem 9.** For every \(r\ge1\) there are two connected cubic
formulas of the preceding kind, on the same positive clauses with
\(N=12r+18\) variables, whose normalized sign polynomials agree
in the highest \(3r\) coefficients over \(\mathbb Z\), while their
counts have opposite parity. Even arbitrary functions of just these
coefficients and the positive graph cannot recover parity on all
such instances.

Use two types of blocks, with the edges numbered from zero in
lexicographic order. Block \(A\) has positive graph \(K_4\) and
negative triples \(014,235\). Block \(B\) has positive graph
\(K_{3,3}\) with sides \(012,345\) and triples \(012,345,678\)
(the latter digits index edges). In each block replace the occurrence
of edge zero in the first negative triple by the incoming bit from
the preceding block. Send the value of the local edge zero to the
next block, closing the ring. This preserves all occurrence counts,
and the formula incidence graph is connected.

For a block let its transfer matrix have row indexed by the incoming
bit and column by the outgoing bit. Sum over its other edge bits
satisfying its positive clauses. Give each negative triple the
factor \(1-\prod_{i\in B} (t X_i+(1-t)(1-X_i))\), using the
incoming bit in the replaced position. Thus a ring has polynomial
equal to the trace of its matrix product. In particular degrees of
\(A,B\) are bounded by 6 and 9. Directly summing the 64 possible
local assignments gives
\[
 [t^0,\ldots,t^6]A=
 \begin{pmatrix}
 (13,0,-5,6,-7,7,-2)&(19,-1,5,-10,13,-6,1)\\
 (15,-2,-7,0,2,-5,2)&(24,-10,0,4,-8,5,-1)
 \end{pmatrix}.
\]
In particular \(\deg\det A=9\) with leading coefficient \(-8\).
At \(t=1\) the two matrices are
\[
 A(1)=\begin{pmatrix}12&21\\5&14\end{pmatrix},\qquad
 B(1)=\begin{pmatrix}65&109\\38&73\end{pmatrix}.
\]
For example the latter entries can be counted by selecting a
nonempty set of columns in each row of the \(3\times3\) edge array,
requiring their union to contain every column, excluding full rows
two and three, fixing the first bit and testing the incoming bit
in place of that bit in the first negative clause.

Compare \(A^r B A^r B\) and \(A^{r+1} B A^{r-1} B\) around the
ring. Both can use the same ordered copies of the positive graphs,
changing only the connections between them. The trace difference is
\[
 (\det A)^{r-1}
   \left(\operatorname{tr}(ABAB)-\operatorname{tr}(A^2B^2)\right).
                                                               \tag{19}
\]
For example, diagonalize a generic \(A\) with eigenvalues \(x,y\).
The diagonal contributions cancel and the off-diagonal ones have
common factor \((xy)^{r-1}\). The identity is polynomial and hence
specializes to the stated matrices. Its degree is at most
\(9(r-1)+30=N-3r+3\). In fact the parenthesis has degree at most
27. It equals \(-\det(AB-BA)\), by expanding a two by two
determinant. To make the small computation reproducible, the
corresponding four rows of coefficients for \(B\) are
\[
 \begin{array}{c|rrrrrrrrrr}
 00&104&-134&181&-116&25&25&-36&20&-4&0\\
 01&129&-86&124&-99&68&-38&9&6&-5&1\\
 10&104&-70&-11&46&-42&3&20&-16&4&0\\
 11&161&-154&125&-55&-16&20&-9&-2&4&-1
 \end{array}
\]
Multiplication gives degrees \(30,29,28,27\) of that determinant
as \(0,0,0,-16\) respectively. Hence the first differing coefficient
from the top is at exactly \(9r+18=N-3r\). At \(t=1\) the count
difference is \(62209\cdot63^{r-1}\), odd for every \(r\).
Both counts have nonzero degree-\(N\) coefficient by (15) and
multiplicativity over \(2r\) copies of \(K_4\) and two of \(K_{3,3}\).
Thus the common band is not a consequence of padding the polynomial
with zero coefficients. This comparison is for the scalar sign
polynomial, not a claim about algorithms inspecting the wiring.

**Corollary 10.** Modulo two the identical band has exactly
\(9r-2\) layers, asymptotically three quarters of \(N\). Indeed
\(\det A=1+t+t^3\bmod 2\), and the commutator determinant
has degree 23 modulo two. For general precision \(p\ge1\), write
\(\det A=1+t+t^3+2D\), where \(\deg D\le9\).
Terms with at least \(p\) factors of \(2D\) vanish. Hence the
difference modulo \(2^p\) has degree at most
\[
    \min(9r+18,\ 3(r-1)+6(p-1)+27).
\]
Even if \(p=o(N)\) grows, the common band has length at least
\((3/4-o(1))N\). The target counts still differ modulo two.

## 10. Reproduction and scope

Run `python -B experiments/sign_jets.py` in the research directory.
The [certificate](../results/sign_jets.json) records integers in
ascending degree order, with binary polynomials in the span tests
encoded by their bit masks. It includes a scaled inventory example
(\(N=64,r=2,a=2\), testing packing rather than the asymptotic
schedule), determinant and direct cube tests, matching correction
tests, signed counts, truncated kernels, graph histograms and
the connected rings. The tests check components of the proofs.
They do not implement the full asymptotic algorithm of Theorem 6.
The results here are mathematical arguments with finite checks.
They have not been formalized in Lean.
