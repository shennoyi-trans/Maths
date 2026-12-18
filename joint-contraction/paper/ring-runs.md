# Contracting long runs on the single-ring instance

Consider [One ring, Theorem 4](one-ring-middle.md), with \(m\)
sites in cyclic order and a bijection \(\pi\) from edges to sites.
Put \(s=|U|\) and let \(a\) be the number of transitions \(0\to1\)
on the indicator of \(U\). Write \(x_i=[i\in U]\).
The set is allowed when
\[
       x_{\pi(i)}(x_i\lor x_{i+1})=0\qquad\text{for every }i.
\]
Then exactly \(s+a\) distinct sources see a one. Thus its complete
weight in the original integer count is
\[
                   (-1)^a 2^s5^{m-2s-a}.                         \tag{1}
\]
The empty set obeys the same formula. The full set is forbidden.
Set \(d=m-2s-a\). Its interpretation is the number of rows with
three zeros. In particular \(2s+a\le m\).
Within each \((s,a)\) layer every term has the same sign.
The following bounds sum across words without listing them.
All logarithms are binary. Work with \(1\le h\le m/2\).

## 1. A simultaneous filter for the two exclusions

**Theorem 1.** There is a randomized polynomial-space algorithm
returning the exact integer counts for all \((s,a)\) with \(a\le h\)
simultaneously with failure probability at most \(2^{-t}\), for
\(1\le t\le m\). Its time exponent is
\[
 O\left(\log m+
 \frac{m^{8/9}+(h+t)\log^3(2+m/(h+t))}{\sqrt{\log m}}\right).      \tag{2}
\]
The same proof allows arbitrary additional fixed unary weights of
polynomial bit length. In particular at \(t=h\) the exponent is
\(O(m/(\log m)^{3/5})\) for
\(h=O(m/((\log m)^{1/10}(\log\log m)^3))\).
The word restriction is on the physical ring, with all reads
left in their actual positions.

**Proof.** Write the forbidden tests as the \(2m\) occurrences
\(x_{\pi(i)}x_i\), \(x_{\pi(i)}x_{i+1}\). The tests can repeat,
and each site belongs to at most four tests. Let \(G_0\) list all
occurrences. The family of candidate ring words **before testing**
has cardinality at most
\[
             W=2\sum_{j=0}^{2h}\binom mj,
\]
since the initial bit and the transition locations determine
the word. Its logarithm is \(O(h\log(2+m/h))\).
Choose \(K=\lceil\log W\rceil+t+\lceil\log(2m)\rceil+1\).
While \(|G_i|>2K\), choose a uniform subset \(G_{i+1}\) of
\(\lfloor |G_i|/2\rfloor\) occurrences. Let \(J\) be the
last level. For a fixed word write \(v_i\) for the number of
violations on \(G_i\). Conditional on the previous choices,
if \(v_i>K\), the chance that \(v_{i+1}=0\) is at most
\[
 \left(\frac{\lceil |G_i|/2\rceil}{|G_i|}\right)^{v_i}
 \le 2^{-v_i}(1+1/|G_i|)^{v_i}<3\cdot2^{-v_i}.
\]
Indeed all violations must lie in the unchosen part. Taking
the union over the \(W\) words and \(J\le m\) levels costs
at most \(3mW2^{-K-1}\). Uniform subsets can use a uniform
integer below a binomial coefficient by rejection. Capping
each draw after \(t+\lceil\log(2m)\rceil+2\) trials costs at
most \(2^{-t}/8\) additional failure probability. Thus with the
stated confidence, every candidate word obeys
\[
                 v_{i+1}=0\ \Longrightarrow\ v_i\le K.         \tag{3}
\]
For an exact deterministic variant see Section 2.

On this simultaneous event the following is an integer identity
on **all** candidate words:
\[
 [v_0=0]=[v_J=0]\prod_{i<J}
     \left(\sum_{A\subseteq G_i,\ |A|\le K}
                         (-1)^{|A|}\prod_{e=uv\in A}x_ux_v\right). \tag{4}
\]
If \(v_0=0\) only empty sets contribute. If \(v_J>0\) the
direct test kills the product. Otherwise at the last nonzero
level the parenthesis equals \((1-1)^{v_i}=0\) by (3).
This is the last-failure argument from
[Multiscale filter, Lemma 2](multiscale-filter.md). Here the
comparison is an AND, not a disagreement. Many valid words
have linearly many unequal endpoints. A small cut estimate for
the original conflict graph would not suffice.

To evaluate (4), split the physical ring into \(O(m^{1/4})\)
consecutive bins of size \(O(m^{3/4})\). Guess their subtotals
for \(s\) and the number of upward transitions, checking the
latter across the bin ends by passing the actual boundary bits.
Test the coarsest graph directly. For each level and bin pair
guess the number of marked occurrences. Check the cutoff and
encode only their subset by a shared binary index, rejecting
unused indices. Both endpoints decode the same list and require
one on every marked endpoint. There is no guess of the read bit
besides the actual word at its owner. Multiply by the sign for
the guessed total. Internal marks are summed inside a bin.

Per level the bit cost is \(O(\sqrt m+K\log(2+m/K))\) by the
binomial bound on all subsets of the prescribed total size.
There are \(O(\log(2+m/K))\) levels including the final test.
Count guesses cost exponent \(O(\sqrt m\log^2 m)\).
Even when \(K>m\) the final test costs at most \(2m\) wires.
Each bin has degree and local enumeration exponent
\(O(m^{3/4}\log m)\) since every physical site occurs at
bounded degree per level. Local integer counts have polynomial
bit length. Apply the Boolean digit argument of
[Hidden sum, Proposition 1](hidden-sum.md) with scale
\(O(m^{8/9}+K\log^2(2+m/K))\), at least \(m^{8/9}\).
This gives (2) after substitution. All signs can be applied
outside the Boolean solver. \(\square\)

The sampling event concerns the graph of tests and a prescribed
family of words. It is independent of the weights and their
cancellations. There is no sampling of summands or numerical
approximation of the answer.

## 2. Exact verification and removal of the random choices

**Theorem 2.** Theorem 1 holds deterministically at \(t=1\).
More generally, the ring restriction may be replaced by any
family \(\mathcal X\) of at most \(2^H\) candidate words
testable by the same bins with \(O(m^{8/9})\) additional wires,
\(O(m^{3/4}\log^c m)\) incident degree and local exponent,
and \(O(\sqrt m\log^c m)\) bits of external guesses, for fixed
\(c\). Assume each accepted word has exactly one valid encoding.
For any bounded-occurrence list of \(O(m)\) forbidden binary
patterns on pairs of sites, the resulting exact integer sum
has polynomial-space time exponent
\[
 O\left(\log m+
     \frac{m^{8/9}+K\log^2(2+m/K)}{\sqrt{\log m}}\right),
       \qquad K=O(1+H).                                        \tag{5}
\]
Fixed constant-arity patterns also work by passing at most a
constant number of reads for a marked pattern. We use the
pair version below. Unary weights are applied only at the end.

**Proof.** Grow all the lists online, certifying each prefix
from the smallest list back to the largest. A direct attempt to
halve the finest list by conditional expectation would have
to enforce all the previously fixed tests without compression.
The following incremental construction instead keeps a verified
filter at every step.

Process the original list in prefix order. For a prefix of size
\(j\) write \(V_j(x)\) for its violation count. Suppose the
prefix has an exact test for \(V_j=0\). Adding a single integrity
test handles \(V_{j+1}=0\), but repeated use would grow the
network. To rebuild it we will maintain a stronger invariant per
level: the **number** of violations on the larger list, when
the next list has none, is at most the cutoff. In particular
this invariant is local to a pair of lists.

Here is an explicit way to select the smaller list without ever
computing a dense conjunction. Fix the current list \(G\) with
\(N\) occurrences. Visit them in order. Maintain a selected
list \(L\) and a discarded list \(D\) of processed occurrences.
For each word surviving \(L\), let \(u\) be its number of
violations on \(D\). Initially \(u=0\). Set
\[
             \Psi=\sum_{x\in\mathcal X,\ v_L(x)=0}2^{u(x)} .
\]
When the next test is violated, including it kills that word,
and discarding it doubles its contribution. Thus the fair
average of the next two potentials equals the current one.
To control the size as well, use instead the potential
\[
           \Psi+ 2^H\,2^{|L|}(3/2)^{N-j}
                                  \,2^{-3N/4},
\]
where \(j\) has been processed. Replace \(3N/4\) in this
formula by its floor. The initial value is at most \(2^{H+1}\)
for \(N\ge 8\). The second term likewise respects the fair
average. Choose the smaller potential. At the end
\(|L|\le\lfloor3N/4\rfloor+1\) and every surviving word has
at most \(H+1\) violations. This is the desired reduction of
the number of tests, at a constant factor per level.

There is still a circularity to address. Computing \(\Psi\)
requires enforcing \(L\), which can itself be large. We resolve
this by **maintaining the same construction online at every
level**, sending each retained occurrence immediately down to
the next level. The following precise procedure also replaces
the global size potential by a prefix size bound with a known
capacity at every level.

Let \(H\ge0\) be an integer upper bound for the binary
logarithm of the candidate count. Put \(K=H+1\).
Set the capacity \(N_0\) to the full list size. While
\(N_i>8K\) allocate the next capacity
\(N_{i+1}=\lfloor3N_i/4\rfloor+1\). At each allocated
nonterminal level keep the above potential with \(N=N_i\),
even if the eventual number of received tests will be smaller.
At all prefixes the second term bounds \(|L|\) by \(N_{i+1}\)
because \((3/2)^{N_i-j}\ge1\). Each word surviving \(L\)
has \(u\le K\), since its own \(2^u\) is bounded by the
full potential. At a terminal level simply store all tests.

When deciding whether to forward an arriving occurrence \(e\)
at level \(i\), the needed quantity is
\[
       A_i(e)=\sum_{x\in\mathcal X}
             [v_{G_{i+1}}(x)=0]\ \delta_e(x)
                   \sum_{\substack{S\subseteq D_i\\|S|\le K}}
                                  \prod_{a\in S}\delta_a(x),    \tag{6}
\]
where \(G_{i+1}=L_i\) is the current forwarded prefix and
\(\delta\) is the violation bit. On survivors, the subset sum
is \(2^u\) since all subsets of actual violations have been
included. On other words it is multiplied by zero. The difference
of the two new first terms (discard minus retain) is \(2A_i(e)\).
Compute the difference of second terms directly by rational
arithmetic. In (6) the prefix test uses (4) **only at strictly
deeper levels**. Its validity is already established there for
the actual prefix. In particular no recursive solver call is
made by a digit oracle. One network includes the stored filters,
the extra positive subset sum at level \(i\), and a direct
test of \(e\).

After choosing retain, process \(e\) at level \(i+1\) before
returning. The deeper levels do not need the newly updated
assertion at the parent. After discard, only \(D_i\) changes.
This proves the invariants inductively from empty lists. The
number of calls over the entire construction is bounded by
the sum of capacities, \(O(m)\). Each call has the same wire
and bit estimates as (4) with \(O(\log(2+m/K))\) levels.
The parenthesis in (6) uses plus signs in place of the alternating
ones. For a forbidden pattern \((a,b)\) a mark requires the
two endpoint bits to equal their respective prescribed values.
At bounded arity use a source owner and ordered bin-pair subset
codes for its requested endpoints, with matching local marks.
This preserves both the code length up to constants and degree.
Now use the final filter to compute the weighted counts. This
proves (5), and substituting \(H=\lceil\log W\rceil\) proves
the deterministic assertion of Theorem 1. \(\square\)

An alternative exact certification of any proposed hierarchy
goes from the terminal level back to the root. For each level,
sum \(\binom{v_i(x)}{K+1}\) over candidate words passing the
already certified child. Use exactly \(K+1\) positive marks.
The integer is zero if and only if no violation of (3) exists.
This test does not use signed weights on the candidate words.

## 3. Many transitions, arbitrary permutations

**Corollary 3.** Fix an integer \(1\le l\le(\log m)^c\) for
constant \(c\). Write
\[
 n_{u,b}=\#\{i:(x_{i-l},\ldots,x_{i-1})=u,\ x_i=b\},\qquad
 E_l(x)=\sum_{u\in\{0,1\}^l}\min(n_{u,0},n_{u,1}).
\]
For \(2^l\le m^{1/8}\), the exact contribution of **all**
words with \(E_l(x)\le h\), by \(s,a\), takes the time of
(5) with
\[
       K=O(1+2^l+l+h\log(2+m/h)).
\]
In particular this meets the same target range as Theorem 1.
This includes words with a linear number of transitions and
independent errors relative to a different prediction at each
context. It counts each word only once even in a tie.

**Proof.** Define a deterministic prediction rule on the \(2^l\)
contexts by the more frequent continuation of that context, with
zero in a tie. The word is recoverable from this truth table,
the first \(l\) bits and the set of errors, by forward prediction.
The description bound follows from the binomial estimate. One
does not need to transmit the rule to the sites. Guess the
context count subtotals for each bin and check their sum at
the end, using \(O(m^{3/8}\log m)\) bits. Pass the last \(l\)
bits across bin boundaries including the cyclic closure. The
subtotals of a given word are unique. Check the condition on
the resulting histogram. All the new quantities are local and
the bin degree and exponent bounds continue to hold. Apply
Theorem 2. The restriction for \(l=1\) already includes the
few-run case when \(E_1\le2h\), since copying the previous
bit makes \(2a\) errors. \(\square\)

### An exact test of what remains

Even when the vertical reads never use their own endpoints one
cannot simply discard the rest of the \((s,a)\) coefficients.
For example take \(\pi(i)=i+2\bmod m\) with large \(m\).
The exclusion graph forbids distances one and two around the
ring. Every surviving word has \(s=a\), so at every fixed \(s\)
all nonzero terms have one sign. For \(m=8r\) set every even
position to zero and allow an arbitrary subset of the \(2r\)
sites \(1\bmod4\). At \(s=r\) this already gives
\(\binom{2r}{r}\ge 2^{2r}/(2r+1)\) words. For the above
asymptotic regime the number of words meeting the predictor
bound is \(2^{o(m)}\). Thus exponentially many omitted words
contribute a **nonzero integer** at this middle coefficient,
even for the union over all the stated context lengths.
The directed shift itself has a bounded-state algorithm.

More generally one can rule out a simple extension by small
lists without assuming a particular permutation. For every
legal \(\pi\), add the ring edges to the conflict graph.
The degree is at most six. Greedy deletion gives an independent
set of size at least \(m/7\). On all its subsets,
\(s=a\) and (1) has sign \((-1)^s\). At
\(s=\lfloor m/14\rfloor\) these yield at least
\(2^{\lfloor m/7\rfloor}/(m+1)\) different words. Removing
any \(2^{o(m)}\) candidates leaves a nonzero residual in this
one layer for **every** permutation. The argument is about
term selection. It puts no restriction on summing out other
variables or on cancellation between different layers.

## 4. Reproduction

Use Python 3.13 with assertions enabled.

    python -B experiments/ring_runs.py

The [checker](../experiments/ring_runs.py) and [integer record](../results/ring_runs.json)
compare (1) to the original local table on 1,292,616 words
over all 5,413 legal permutations at sizes three through eight.
The deterministic hierarchy is tested on specified word families.
For the 160-site rotation the five lists have lengths
320, 213, 152, 107 and 76. The last list eliminates 12,615
of the 25,442 candidates. The other levels cancel 186 more,
leaving 12,641. The code compares conditional potential
differences with direct integer sums, checks the final certificates
and records the exact occurrence masks. It enumerates candidates
in these tests rather than calling the asymptotic digit solver.
The assertions here are mathematical and finite computational
checks outside Lean.

## 5. Eliminating exponentially many free choices before the filter

Let \(I\) be **any** fixed independent set of the union of the
conflict graph and the physical ring. Put \(B=[m]\setminus I\).
For an allowed \(X\subseteq B\), define
\[
 L_i(X)=[X\cap N_G(i)=\varnothing],\qquad
 j_i(X)=[i-1\in X]+[i+1\in X] \quad(i\in I).
\]
Here \(G\) is the conflict graph alone. Write \(a(X)\) for the
number of runs after setting all \(I\) bits to zero.

**Theorem 4.** The full unsigned enumerator of allowed words
by \(s,a\) equals
\[
  \sum_{X\subseteq B\ {\rm allowed}}
          z^{|X|}w^{a(X)}
          \prod_{i\in I}(1+L_i(X)z w^{1-j_i(X)}).                \tag{7}
\]
One can apply (5) to the **exterior words only**, even though
(7) inspects up to six bits scattered across bins per free site.
In particular all completions of exterior words with at most
\(h\) runs in the cyclic ordering of \(B\), or satisfying the
predictor test of Corollary 3 there, admit the bound (8) below
using their respective exterior description lengths. The same
method works for any exterior family satisfying Theorem 2
provided the local tests and binning are as specified below.

**Proof.** Setting a free bit to one adds one to the number of
selected sites, and changes the run count by \(1-j_i\), because
the number of runs equals the number selected minus the number
of adjacent selected pairs. No edge of either graph joins two
free sites. This proves (7) including the case of negative
individual powers of \(w\), whose overall exponent is nonnegative.

Guessing the three bits for \(L_i\) and the neighbour values
at every free site before applying Theorem 2 would charge
\(\Theta(|I|)\) extra bits. We avoid those guesses by counting
how often each of three predicates holds.

For every index \(i\) and \(j=0,1,2\), let
\(c_{i,j}(X)=L_i(X)[j_i(X)=j]\). For each \(j\) we need
the histogram of \(C_j=\sum_i c_{i,j}\). For clarity these
predicates need not be single forbidden patterns. A marked
predicate reads its at most six inputs by ordered bin-pair
requests at its owner. All such lists have bounded occurrence.
We prove that a bounded-occurrence sum of Boolean predicates
on \(\mathcal X\) can be tracked in polynomial space and exponent
\[
 O\left(\log m+
 \frac{m^{8/9}+\sqrt{mK}\log(2+m/K)}{\sqrt{\log m}}\right),
 \quad K=\min(m,H+1).                                         \tag{8}
\]
Here \(2^H\) bounds the number of candidate exterior words.
The candidate tests must use bins in which the base statistics
\(|X|,a(X)\) are available by subtotals with the wire, degree
and query bounds in Theorem 2. In the two cyclic applications
use consecutive physical bins after removing \(I\). A transition
over a removed zero and a transition directly between successive
exterior sites can both be counted from adjacent exterior bits.
Test the remaining conflicts by Theorem 2. Its cost fits (8)
since \(\log(2+r)=O(\sqrt r)\) for \(r\ge1\).

### An exact histogram from sparse signed moments

Consider a list of \(N\le m\) predicates with values \(c_i(x)\).
If \(N\le 256K\) just read them. Otherwise split their list into
two approximately equal sublists by choosing a sign \(\sigma_i\)
for each. We want
\[
 |\sum_i\sigma_i|\le 2\sqrt{NK},\qquad
       |\sum_i\sigma_i c_i(x)|\le 2\sqrt{NK}
                   \quad\text{for all }x\in\mathcal X.
\]
At greater sizes use the following deterministic construction.
The trivial case \(H+1>m\) was already handled by direct reads.

Use the sum of the \(2K\)-th powers of the displayed imbalances,
including the constant-one row, as a potential. Under independent
uniform signs each row has expected power at most
\((2K)^K N^K\). Indeed surviving tuples of positions in the
power expansion have even multiplicities, and are covered by
all pairings with one arbitrary index per pair. There are at
most \(2^H+1\le2^K\) rows. By conditional expectation the final
potential can be kept at most \((4KN)^K\). Each absolute
imbalance is then at most \(2\sqrt{KN}\). Keep the plus signs
as the next list, of size at most \(3N/4\).

Here is why constructing the signs fits the bound. For fixed
prefix signs let \(A\) be the signed subtotal of the fixed
predicates and \(B'\) the count of true predicates among the
unfixed ones on a given word. Its conditional moment is
\[
             (2K)!\,[z^{2K}]\exp(Az)\cosh(z)^{B'}.
\]
Expand \(\cosh(z)^{B'}\) in powers of \(\cosh(z)-1\)
using the binomial theorem. This is a polynomial in \(A,B'\)
of total degree at most \(2K\). The two prospective choices
are evaluated on all candidate words by summing these polynomials.
The constant row is immediate. Computing the moments needs only
marks of size at most \(2K\): separate positive, negative and
unfixed counts and expand their powers in the binomial basis
using finite differences. For a binomial of a count, sum over
subsets of true predicates of exactly the indicated size.
Encode each such mark by the subset requests of Theorem 2,
checking all its inputs. This is a single solver call per
choice of basis indices and subtotals, not an enumeration of
physical words. All coefficients have polynomial bit length
by the factorial formula, or by finite differences of integers
bounded by \((2m)^{O(K)}\). The number of sign decisions is
\(O(m)\) by geometric shrinkage.

Let \(C_i(x)\) denote the true count on list \(i\) of length
\(N_i\), with 0 denoting the original one. Write
\(D_i=C_i-2C_{i+1}\), so \(|D_i|\le\lfloor2\sqrt{KN_i}\rfloor\).
Read the final small list directly. Guess **all** integer
\(D_i\) in their bounds, checking \(C_0\) by reconstruction
from these guesses and the final count. To enforce each guess
use the Lagrange indicator polynomial of degree
\(2\lfloor2\sqrt{KN_i}\rfloor\) on that interval applied to
the actual difference. Crucially every difference has the
promised range on every candidate before imposing any guesses.
Products of the indicators thus give exact joint histograms.
As in the potential calculation use binomial marks separately
on the two parts of each split. The number of guesses and
basis indices has logarithm \(O(\log^2 m)\). Their total
wire length is bounded, apart from the bin-pair rounding, by
\[
 O\left(\sum_i \sqrt{KN_i}\log(2+N_i/K)\right)
 = O(\sqrt{Km}\log(2+m/K)).
\]
Each site has polylogarithmically many appearances across the
lists. This proves (8) by the same digit solver and applies to
a fixed number of histograms jointly. Lagrange denominators
divide the interval-length factorial at each level, so clearing
all denominators costs only polynomial bit length.

Finally for each histogram multiply the exterior contribution
by \(\prod_{j=0}^2(1+z w^{1-j})^{C_j}\). Use integer binomial
coefficients and restore (1) by the two final degrees.
This proves Theorem 4. \(\square\)

For \(K=O(m/((\log m)^{1/5}(\log\log m)^2))\) this meets
the \(3/5\) target. At \(X=\varnothing\) all subsets of \(I\)
are included simultaneously. Their actual signed sum is
\(5^{m-3|I|}123^{|I|}\), since one isolated selection multiplies
the baseline by \(-2/125\). This use of (7) allows the
exponentially large family in Section 3 to be summed with
all cancellations. A general exterior still has up to
\(m-|I|\) unconstrained bits.

For a more explicit arithmetic check, the three correction
factors after restoring (1) are
\[
             123/125,\quad 27/25,\quad 3/5.
\]
Hence **every** available site gains a factor of three, and a
site touching exactly one selected ring neighbour gains three
powers of three. For each fixed exterior the exact ternary
valuation of the completed sum is
\(C_0+3C_1+C_2\). All available sites can be turned on
simultaneously, so the net exponent of five after paying the
denominators is nonnegative. In particular a computation modulo
\(3^p\) after this elimination only needs exteriors with
\(C_0+3C_1+C_2<p\). Different exteriors can cancel further.
This precision filter alone does not force small exterior
description length.

Run **python -B experiments/ring_free.py**. The
[checker](../experiments/ring_free.py) compares the full
\((s,a)\) tables against the original four-entry sum for
thirteen fixed permutations at sizes 4 through 16. On a separate
2,304-column Boolean test it checks the moment construction,
including finite differences, two levels of signs, reconstruction
of all counts and selected Lagrange nodes. The [record](../results/ring_free.json)
stores the exact statistics. These tests evaluate finite sums
directly and do not benchmark the contraction solver.

## 6. Adjacent free sites and the surviving modulus

Now let \(I\) be independent in the **conflict graph only**.
The degree bound four guarantees \(|I|\ge m/5\) greedily.
The physical ring may have edges within \(I\). For an allowed
exterior \(X\), remove the blocked free sites and call the
remaining set \(A\). It is a proper subset of the ring since
the conflict graph has edges. Its induced components are paths.
For \(v\in A\) put \(j_v\) equal to the number of ring neighbours
in \(X\). Define \(\lambda_v=(-2/125)(-5)^{j_v}\).

**Theorem 5.** Relative to the weight of \(X\) alone, summing
all choices on \(I\) gives a product over the paths \(P\) of
\[
 B_P=\sum_{Y\subseteq P}\prod_{v\in Y}\lambda_v\,(-5)^{e_P(Y)} .
\]
Every such factor is divisible in the 3-adic integers by
\(3^{\lceil |P|/2\rceil}\). For even path lengths the valuation
is exactly \(|P|/2\). For an odd path of length \(2b+1\) in
vertices, number its vertices from 1. Then
\[
  B_P/3^{b+1}\equiv
   \sum_{\substack{1\le v\le 2b+1\\v\ {\rm odd}}}
                   \frac{1+\lambda_v}{3} - b \pmod 3.           \tag{9}
\]
The fractions are interpreted by dividing the numerator first.

**Proof.** The product follows from
\(5^m(-2/125)^s(-5)^{e_{\rm ring}(U)}\), equivalent to (1).
Expand \(-5=1-6\) on internal selected adjacencies. Choosing
edge set \(F\subseteq E(P)\) forces its endpoint set \(V(F)\)
into the selection. Therefore
\[
 B_P=\sum_F (-6)^{|F|}\prod_{v\in V(F)}\lambda_v
                        \prod_{v\notin V(F)}(1+\lambda_v).
\]
Each \(\lambda_v\equiv -1\bmod3\). The valuation of a summand
is at least \(|F|+|P|-|V(F)|\), which equals \(|P|\) minus
the number of nonempty edge runs in \(F\). At most
\(\lfloor |P|/2\rfloor\) such runs fit. For \(2b\) vertices
only the unique perfect matching realizes the minimum cost,
giving a unit after division by \(3^b\). For \(2b+1\) vertices
there are two possibilities at minimum cost. A matching leaves
one odd vertex uncovered, or one run uses two edges and all
others use one, with no uncovered vertex. In the second case
the doubled run has \(b\) possible positions. The factors
\((-6)/3\equiv1\) and \(\prod_{v\in V(F)}\lambda_v\equiv
(-1)^{|V(F)|}\) give sign **minus** in the second case.
Thus the doubled runs contribute \(-b\), as reflected by the
signed form of (9). \(\square\)

In particular the obstruction to iterating this modulus has
a concrete description. At precision one only exteriors blocking
all sites of \(I\) survive. At that modulus the ring interaction
is one, and the answer is
\[
                   Z_\pi\equiv 5^m I_G(-1)\pmod3 ,
\]
where \(I_G\) is the independence polynomial of the conflict
graph. Thus the remaining problem already includes a signed
sum on a graph with the full read permutation. The free path
calculation preserves all higher digits by its exact formula.
At a fixed exterior a path of any length is summed by two
states, remembering just the last selected bit.

### Exact valuation at every length

**Corollary 6.** Write \(a,b\in\{0,1\}\) for the exterior
selection bits immediately before and after an available path,
setting a blocked site to zero. In addition to the even case,
one has the exact formula
\[
 \nu_3(B_{2r+1})=
 \begin{cases}
  r+1 & a=b,\\
  r+3+\nu_3(r+1)& a\ne b.
 \end{cases}                                                   \tag{10}
\]
In particular one may add these valuations over all paths for
the exact valuation at each fixed exterior.

**Proof.** When \(a=b\) and \(r\ge1\), the \(r-1\) interior
odd vertices in (9) have \((1+\lambda)/3=41/125\equiv1\).
Each odd endpoint contributes one for boundary zero, zero for
boundary one. Subtracting \(r\) leaves \(1\) or \(-1\).
For \(r=0\) check the three single-site factors directly.

For mixed endpoints put \(u=-2/125\). The transfer across a
site without the right boundary is
\(M=\left(\begin{smallmatrix}1&u\\1&-5u\end{smallmatrix}\right)\),
with row the preceding bit and column the new one. The path
value at length \(k\) is \(e_a^\top M^k(1,(-5)^b)^\top\).
Thus with \(T=27/25,\ D=12/125\) its recurrence is
\(B_k=T B_{k-1}-D B_{k-2}\). In the mixed case \(B_0=1\)
and \(B_1=T\), giving
\[
 B_{2r+1}=\sum_{l=0}^{r}
      \binom{r+1+l}{2l+1}(-D)^{r-l}T^{2l+1}.
\]
The first summand has valuation \(r+3+\nu_3(r+1)\).
For \(l\ge1\) the binomial numerator before dividing by
\((2l+1)!\) contains \(r+1\). Hence relative to the first
summand the gain is at least
\(5l-\nu_3((2l+1)!)\ge4l\), by summing the floors of
\((2l+1)/3^j\). This proves (10) without an assumption on
the path length. \(\square\)

Run **python -B experiments/ring_free_paths.py** for the
[path check](../experiments/ring_free_paths.py) and
[record](../results/ring_free_paths.json). It checks all four
boundary pairs at lengths 1 through 84, including direct
enumeration up to length 10, and compares 1,246 exterior sums
with the original four-entry table on 17 instances.
