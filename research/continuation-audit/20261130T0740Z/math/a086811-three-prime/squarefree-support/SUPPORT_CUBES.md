# Prime-index support counts and two positive support cubes

Status: ordinary mathematical identities and exact author certificates.
The positive blocks below are specified subfamilies of the canonical
prime-index sum. The omitted sum is not proved nonnegative. This packet
does not establish the all-prime or all-index conjecture, run another
canonical interval computation, or claim Lean catalogue acceptance.

## 1. Exact support counts from the source formula

Use Gallot–Moree–Hommersom,
[arXiv:0803.2483v1](https://arxiv.org/pdf/0803.2483v1), Theorem 5, with
the source-exact normalization fixed in the frozen companion
`../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md`.
For an odd prime q, write

\[
 e_q=\sum_{L\mid P_q}\frac{K_L(q)}{6D(L)},\qquad
 P_q=\prod_{3\le p<q}p,\quad D(L)=\prod_{p\mid L}(p+1).       \tag{1}
\]

Here K_L(q) is the sum of the paired Euler integers T_lambda(L) over
partitions of q into odd parts whose least common multiple is exactly L.
Partitions with all parts distinct have paired term zero at odd degree;
only partitions with repetition contribute. A part q could only occur
in the singleton (q), which also has zero paired term. Nonsquarefree
least common multiples have zero source weight. Thus (1) includes every
term in Theorem 5 and has no omitted nonzero contribution from the
largest prime q. The weights are the reduced prime weights, with the
factor 6; literal full ordinary-partition weights are not substituted.

Define the modified cyclotomic polynomial and paired coefficient by

\[
 C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
 A_d(q)=[x^q]\big(C_d(x)+C_d(x)^{-1}\big).
\]

In particular C_1=1-x and A_1(q)=1 for q>=2. For squarefree odd L,

\[
 A_L(q)=\sum_{d\mid L}K_d(q),\qquad
 K_L(q)=\sum_{d\mid L}\mu(L/d)A_d(q).                     \tag{2}
\]

To prove the first equality, expand both Euler products as ordinary
partitions with parts dividing L. If a partition has actual least
common multiple d, then
mu(L/j)=mu(L/d)mu(d/j) for each part j. The common sign change either
preserves or swaps the two products in T, so its value is T_lambda(d).
Grouping by actual d gives the first identity; Mobius inversion gives
the second. This also proves that all terms in one exact support have
the same denominator in (1).

## 2. The minimal support obstruction

For an odd prime p<q,

\[
 C_p(x)=\frac{1-x^p}{1-x},\qquad
 C_p(x)^{-1}=\frac{1-x}{1-x^p}.
\]

The polynomial has degree p-1<q. Since q is a different prime,
q is not zero modulo p, and hence

\[
 A_p(q)=-\mathbf1_{p\mid q-1},\qquad
 \boxed{K_p(q)=-1-\mathbf1_{p\mid q-1}<0.}                \tag{3}
\]

Thus supportwise nonnegativity fails for every singleton-prime support.
The first odd-prime example is q=5, L=3: the sole contributing partition
with this support is (3,1^2), with T=-1 and weight -1/24. The full
coefficient is nevertheless e_5=1/6-1/24=1/8>0. At q=3 only L=1
contributes, so q=5 is minimal in the domain of Theorem 5.

Even grouping all singleton-prime supports with L=1 is insufficient in
general. Their exact total is

\[
 \frac16\left(1-\sum_{3\le p<q}\frac1{p+1}
                  -\sum_{\substack{p\mid q-1\\p\text{ odd prime}}}
                            \frac1{p+1}\right).            \tag{4}
\]

For q=3,5,7,11,13,17 this is respectively
1/6, 1/8, 1/18, 7/144, 1/48, 17/336. At q=19 it first becomes
negative, with value -1/3024. These are all the odd primes through 19.
The canonical e_19=55/1344 remains positive, so supports containing
at least two primes are already necessary for the cancellation.

## 3. A parity sign rule also fails

The q=37 support calculation happens to have
mu(L)K_L(37)>=0 for every support present. That observation does not
extend to all prime q. At the fixed support

\[
 q=59,\qquad L=1155=3\cdot5\cdot7\cdot11,
\]

the exact result is

\[
 \boxed{K_{1155}(59)=-2,\qquad \mu(1155)=1.}              \tag{5}
\]

For this support, the only allowed parts at degree 59 are
1,3,5,7,11,15,21,33,35,55. Exhausting their partitions gives 351 with
exact least common multiple 1155: 45 have T=1, 47 have T=-1, and
259 have T=0. Thus their reduced contribution is -1/6912.

There is also a short, separate Euler-product check of (5). In (2),
the nonzero A_d(59) values among d|1155 are:

| d | mu(1155/d) | A_d(59) | Signed contribution to K |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 55 | 1 | 1 | 1 |
| 77 | 1 | -1 | -1 |
| 385 | -1 | 1 | -1 |
| 1155 | 1 | -2 | -2 |

All other divisor terms are zero, and the displayed sum is -2. The
certificate retains the full sixteen-row table, with the direct and
inverse coefficients separately. The two author calculations agree;
they are not described as an independent review. The original e_59
is positive in the previously independently reviewed canonical packet.
Only the two proposed support sign rules have failed.

## 4. Positive cubes when the support divides q-1

A support cube at a squarefree odd integer P is the union of all
partitions whose exact least common multiple L divides P. Its weight
is the sum over all such L in (1), including L=1 exactly once.

**Theorem A.** If q is an odd prime and P is an odd squarefree divisor
of q-1, then

\[
 K_L(q)=(-2)^{\omega(L)}\quad(L\mid P),\qquad
 \boxed{\sum_{L\mid P}\frac{K_L(q)}{6D(L)}
       =\frac16\prod_{p\mid P}\frac{p-1}{p+1}>0.}         \tag{6}
\]

**Proof.** Every d|P satisfies d<q, so C_d has zero coefficient at q.
For d>1, put B_d(x)=(1-x^d)/C_d(x). This is a polynomial of degree
d-phi(d)<d, and

\[
 C_d(x)^{-1}=\frac{B_d(x)}{1-x^d}.
\]

Its coefficients are periodic with period d from degree zero onward.
Since q is 1 modulo d, its qth coefficient is its first coefficient,
namely mu(d). The same statement is true for d=1, because
C_1^{-1}=1/(1-x) has every coefficient equal to 1. Therefore
A_d(q)=mu(d) for all d|P. Substituting in (2),

\[
 K_L(q)=\sum_{d\mid L}\mu(L/d)\mu(d)
        =\mu(L)2^{\omega(L)}=(-2)^{\omega(L)}.
\]

The final sum factors as
(1/6)prod_{p|P}(1-2/(p+1)), which is (6). QED.

No bound on the number of primes in P is used. For example, the
four-prime case P=1155, q=2311 has cube weight 5/144; the five-prime
case P=15015, q=120121 has cube weight 5/168. These values concern
the specified cube, not the complete e_q at those degrees.

## 5. Positive cubes when the support divides q+1

**Theorem B.** If q is an odd prime and P is an odd squarefree divisor
of q+1, then

\[
 K_L(q)=\mu(L)\quad(L\mid P),\qquad
 \boxed{\sum_{L\mid P}\frac{K_L(q)}{6D(L)}
       =\frac16\prod_{p\mid P}\frac{p}{p+1}>0.}           \tag{7}
\]

**Proof.** Since P is odd, P<q. Again the polynomial coefficient at q
is zero for every d|P. For d>1, q is -1 modulo d, and the inverse
coefficient is the coefficient of degree d-1 in B_d. But d is odd
and greater than 1, so phi(d)>=2 and deg B_d<=d-2. That coefficient
is zero. Only A_1(q)=1 remains in (2), giving K_L(q)=mu(L). The sum
then factors as (1/6)prod_{p|P}(1-1/(p+1)), proving (7). QED.

For the same four- and five-prime supports, q=2309 and q=30029 give
cube weights 385/4608 and 715/9216, respectively. Both primality and
the exact support coefficients are checked in the certificate. These
examples do not compute the full canonical coefficients at those q.

## 6. Exact union and the remaining inequality

Let P_- and P_+ be the odd squarefree radicals of q-1 and q+1.
They are coprime, so the two cubes in (6) and (7) intersect only in
the L=1 support, whose weight is 1/6. Their union, without double
counting, has exact weight

\[
 U_q=\frac16\left(
       \prod_{p\mid q-1,\ p>2}\frac{p-1}{p+1}
      +\prod_{p\mid q+1,\ p>2}\frac{p}{p+1}-1\right).      \tag{8}
\]

This union includes L|P_- or L|P_+. It does not include a support
mixing primes from both sides merely because that support divides
P_-P_+. Equation (8) has no asserted universal sign.

The exact remaining condition for prime positivity is

\[
 \sum_{\substack{L\mid P_q\\L\nmid P_-,\ L\nmid P_+}}
      \frac{K_L(q)}{6D(L)}\ \ge -U_q.                    \tag{9}
\]

No proof of (9) is supplied here. In particular, it is false that the
remainder on the left is always nonnegative. Already at q=7, the union
has weight 1/12, the full e_7 is 1/18, and the omitted support L=5
contributes -1/36. At q=37, the union is 3/40 and the exact remainder
is -21751/544320. At q=211, the q-1 cube alone weighs 1/24, which
already exceeds the full canonical coefficient. Thus positive cubes
cannot simply be discarded to infer a lower bound for the full sum.

These identities make the required support mixing explicit. A complete
argument must control mixed and outside supports with their actual
denominators; neither supportwise positivity, a parity sign rule, nor
nonnegative complement is available. The disjoint donor construction
in the separate repair packet is a different partition grouping and
cannot be added to these cube totals without checking overlaps.

## 7. Exact certificate and provenance

`support_cubes.py` imports no prior evaluator. It groups all odd
partitions at q=5 and q=37 by exact least common multiple, checks each
support through (2), and verifies the full sums against the frozen
canonical file. It checks (3) and the first negative singleton prefix
at q=19. For the q=59, L=1155 counterexample it enumerates 1,999
partitions using allowed parts, selects all 351 with exact support,
and records every nonzero term as well as the sixteen Euler-product
terms. It also checks twelve selected neighbor cubes and six exact
union remainders using already reviewed e_q values.

Every calculation uses exact integers and rational numbers. The
Euler-product check exploits the proved inverse period; it does not
sample the large degrees or infer theorems from the example values.
The universal statements (3), (6), and (7) follow from the proofs above.
The code's two algorithms are author cross-checks. Independent review
is separate.

`SUPPORT_CUBES_CERTIFICATE.json` binds the exact input paths and hashes.
The frozen canonical input has SHA256
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`;
the source-normalization companion note has SHA256
`7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139`.
No prior author or reviewer file is changed.

Reproduce from this directory with `python support_cubes.py`. It
deterministically rewrites only `SUPPORT_CUBES_CERTIFICATE.json`.
