# Global-sign frontier after the prime partition packets

Checkpoint dated 2026-11-30. The original sign conjecture remains open
in this work. This note preserves the exact remaining obligation and
one concrete analytic next step; it does not label a reformulation as
a sign theorem or a catalogue acceptance.

## 1. The unchanged target and the verified range

With the pinned constant-one convention C_1=1-x, put

\[
 M_n=n\prod_{p\le n}p,\quad D_n=\prod_{p\le n}(1+1/p),\quad
 H_d=(C_d+C_d^{-1})/2-1,
\]

\[
 e_n=D_n^{-1}\sum_{d\mid M_n}\frac{[x^n]H_d}{d}\qquad(n\ge2).
\]

The registered catalogue normalization is
b(n,Q)=n prod_{p<=n}(p+1) e_n for the permitted auxiliary primes Q>n.
Its multiplier is positive. The remaining all-index sign target is
e_n>=0 at every prescribed n>=2, followed by a proof accepted under
the unchanged catalogue checker. Integrality is a separate established
result; it does not establish this sign.

The independently reviewed finite range is 2<=n<=512, with
e_n>1/81. The isolated degree 1024 and its dyadic difference are also
independently verified: 2/25<e_1024<1/12 and
e_1024-e_512/2>1/54. These statements do not establish the interval
513 through 1023 or any universal induction. The all-index primitive
positivity proposal is false at 196, so it cannot supply such an
induction.

## 2. What the latest reviewed prime packets establish

The source-exact prime formula is

\[
 e_q=\sum_{L\mid P_q}\frac{K_L(q)}{6\prod_{p\mid L}(p+1)},
 \qquad P_q=\prod_{3\le p<q}p,
\]

for odd primes q. The reduced weights, repetitions, squarefree support,
and degree-one convention are all fixed by the companion notes.

* A natural flattening fiber is negative: for every prime q=30t+7,
  t>=1, the fiber with image (15^(2t),1^7) has weight -1/128.
* A constructive repair works simultaneously for all residual-seven
  one-positive-part fibers. Prime-only donors cancel each negative
  term exactly, with a global proof that no donor is used twice.
* Supportwise positivity fails at q=5, L=3. Even a parity sign rule
  fails at q=59, L=1155, where K=-2 although mu(L)=1.
* Entire support cubes have exact positive product formulas when their
  squarefree modulus divides q-1 or q+1. Their omitted remainder may
  be negative, already at q=7. Overlap at L=1 is counted once.

The root's independent donor receipt is
`../odd-prime-repair/INDEPENDENT_DONOR_REVIEW.json`, SHA256
`778d077880917b24b404b8961ad924dae16d9e41e0f77c4ec134c959ab1254ed`.
The independent support receipt is
`../squarefree-support/INDEPENDENT_SUPPORT_REVIEW.json`, SHA256
`9db6e6a461ee570adac4bc54602ab639c39ae7d048ab973af19cac55a486233d`.
Both packets and their author inputs remain frozen.

At prime indices, the exact outstanding support inequality is equation
(9) of `../squarefree-support/SUPPORT_CUBES.md`: the actual mixed and
outside-support remainder must be at least the negative of the known
union weight. Neither positive individual supports nor a nonnegative
remainder can be assumed. At composite indices, the gcd and prime-power
contributions also remain to be controlled; a prime-only argument would
not complete the catalogue theorem.

## 3. A precise tail reformulation for the next analytic attempt

This is an author-derived identity and a research checkpoint, not an
independently reviewed sign result. Its large-prime linearization is a
specialized reformulation of the pre-existing degree-complete U/V
factorization, not a claim of novel closure. The exact pinned source is

`../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md`,
SHA256 `f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727`,
from repository commit `b08702192719d7539f333f5aa3bb0af4f3ea2413`.
Its equations (5), (6), and (9) retain the large-prime mixtures and all
divisor-scale corrections. The prime specialization below has no
nontrivial divisor-scale correction and makes the last prime interval
linear explicitly.

For squarefree odd P write

\[
 Z(P)=\prod_{p\mid P}(1+1/p),\quad
 A_d(q)=[x^q](C_d+C_d^{-1}),\quad
 S(P;q)=\frac1{6Z(P)}\sum_{d\mid P}\frac{A_d(q)}d.
\]

Mobius inversion of the support formula shows that S(P;q) is exactly
the reduced weight of the support cube L|P. Let

\[
 P_{\rm small}=\prod_{3\le p\le q/2}p,\qquad
 G_q=S(P_{\rm small};q).
\]

Let f_k be the primary paper's signed mean
f_k=zeta(2) M(mu(n)a_n(k)). Its exact formula is in
[Gallot–Moree–Hommersom, arXiv:0803.2483v1](https://arxiv.org/pdf/0803.2483v1),
Theorem 6. For even k>=2 it can be written with odd divisors as

\[
 f_k=\frac1{6Z(P_k)}\sum_{d\mid P_k}
       \frac{\mu(d)(a_d(k)-c_d(k))}{d},\qquad
 P_k=\prod_{3\le p\le k}p,                              \tag{10}
\]

where a_d(k)=[x^k]C_d and c_d(k)=[x^k]C_d^{-1} use the modified
convention. The factor 6 follows by pairing d and 2d in the source's
full formula: at even k their coefficient differences agree, their
Mobius signs are opposite, and Z(2P_k)=(3/2)Z(P_k).

The exact prime-tail identity is

\[
 \boxed{e_q=G_q+\sum_{q/2<p<q}\frac{f_{q-p}}{p+1}.}       \tag{11}
\]

**Derivation.** Fix d|P_small and a subset R of the primes between
q/2 and q. In the Euler identity for C_{d prod R}, every substitution
involving two primes of R has degree greater than q. Also
C_d(x^p)=1-mu(d)x^p modulo x^(q+1). Consequently the symmetric pair
linearizes exactly:

\[
 A_{d\prod R}(q)=A_d(q)+\sum_{p\in R}
       \mu(d)(a_d(q-p)-c_d(q-p)).                         \tag{12}
\]

The normalized divisor weights choose each extra prime p with
probability 1/(p+1). Averaging (12) produces (11) with (10), initially
using P_small in place of P_k. That replacement is harmless: if r>k,
adjoining r swaps C_d and C_d^{-1} through degree k, while changing
mu(d) to -mu(d). Thus mu(d)(a_d(k)-c_d(k)) is unchanged, and the
extra prime's normalized weights cancel. All indices k=q-p are even
and satisfy 2<=k<q/2. This proves the reduction to precisely (10).

Four fixed author cross-checks use the frozen Euler-product evaluator
and existing reviewed e_q values; they are not a new interval scan:

| q | G_q | Tail sum in (11) | e_q |
| ---: | ---: | ---: | ---: |
| 5 | 1/6 | -1/24 | 1/8 |
| 7 | 1/12 | -1/36 | 1/18 |
| 19 | 37/576 | -47/2016 | 55/1344 |
| 37 | 2863/62208 | -2657/241920 | 19073/544320 |

At q=37 the needed signed means are f_18=-613/12096, f_14=-1/16,
f_8=-7/72 and f_6=-1/12; they also agree with the primary paper's
Table 6. The source lists universal negativity of f_k as open problem
P3. Neither that sign nor a quantitative bound on it is imported here
as a theorem.

**Concrete next attempt.** Seek a uniform cumulative estimate

\[
 G_q\ \ge\ -\sum_{q/2<p<q}\frac{f_{q-p}}{p+1}.           \tag{13}
\]

This must compare the actual small-prime coefficient with the whole
tail, retaining their arithmetic dependence. It should not assert
that each added prime improves the coefficient: the table already
shows a negative tail. The lower-degree kernels in (10) provide a
specific target for an averaged inequality or a positive paired
representation. A proposed bound should first be checked against the
existing fixed cases q=59 and the minimum at q=211, then proved with
all quantifiers; no broader coefficient scan is scheduled by this
checkpoint. No uniform estimate proving (13) has yet been obtained.

## 4. A short uniform consequence of the frozen support obstruction

The sixteen-row table at q=59, L=1155 gives separately

\[
 \sum_{d\mid1155}\mu(1155/d)a_d(59)=0,\qquad
 \sum_{d\mid1155}\mu(1155/d)c_d(59)=-2.
\]

Since phi(1155)=480 and phi(d)<=480 for every d|1155, every polynomial
term vanishes at n>480. Each inverse coefficient has period d, hence
period dividing 1155. It follows that the formal integer support count
satisfies

\[
 K_{1155}(n)=-2\quad\text{for every odd }n>480
                         \text{ with }n\equiv59\pmod{1155}. \tag{14}
\]

In particular, (14) applies to every prime in that class. At composite
n it is a statement about the paired support count, not an assertion
that the prime-specific denominator in (1) equals the full canonical
ordinary-partition weight. No Dirichlet theorem or claim of infinitely
many primes in the class is needed. This consequence was pointed out
by the root reviewer and uses only the frozen table and periodicity.

## Completion status

The reviewed finite computations, exact counterexamples to auxiliary
claims, disjoint positive blocks, and support-cube identities are
complete at their stated scopes. The global nonnegativity obligation,
its formal proof, and unchanged catalogue acceptance remain open.
The next mathematical task is (13), or another argument that controls
the entire signed remainder; it is not another unbounded scan or an
assumption that partial positive contributions imply total positivity.
