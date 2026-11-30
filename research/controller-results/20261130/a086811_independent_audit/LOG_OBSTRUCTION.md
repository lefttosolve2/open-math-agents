# A086811: an obstruction after full saturation

Research date: 2026-11-30 UTC. Independent complementary audit in `tharunekam/open-math-agents`.

**Result.** The complete normalized mean does not have a coefficientwise nonnegative logarithmic derivative. For the explicitly normalized series

\[
G_1(X)=1+\sum_{n\ge1}e_nX^n,
\]

the exact obstruction is

\[
[X^7]\log G_1(X)=-\frac1{48},
\qquad
\boxed{[X^7]\frac{XG_1'(X)}{G_1(X)}=-\frac7{48}.}
\]

Here `e_1=0`; the constant 1 is a declared generating-series normalization, **not** an application at degree zero of the n-dependent divisor formula. The same sign obstruction holds with constant \(\zeta(2)\), as shown below.

This excludes a positive logarithmic-derivative recurrence even after all primes and squareful divisor contributions needed for each coefficient have been included. It extends the previously recorded finite-prime obstruction in a different direction. It does not refute coefficientwise nonnegativity of the mean itself: \(e_7=1/18>0\).

A second exact consequence is a negative **whole radical-lift block**: the \(a=2\) block contributing to \(e_6\) equals \(-1/12\). Thus the radical decomposition below cannot prove positivity by discarding each nontrivial lift as nonnegative.

No novelty, Lean verification, parent closure, target ownership, or external acceptance is claimed.

## 1. Starting formula and exact radical decomposition

Use the existing same-repository normalized formula, for \(n\ge2\):

\[
e_n=\frac1{2D_n}\sum_{d\mid nP_n}\frac{[X^n](C_d+C_d^{-1})}{d},
\qquad
P_n=\prod_{p\le n}p,
\qquad
D_n=\prod_{p\le n}(1+1/p),
\]

\[
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)}.
\]

Write \(s=\operatorname{rad}(d)\) and \(a=d/s\). Nonzero terms in the exponent require \(d/j\) squarefree, so \(j=au\) for \(u\mid s\). Consequently

\[
C_d(X)=C_s(X^a).
\]

Set \(B_s=(C_s+C_s^{-1})/2\), and let \(S\) be a random squarefree divisor of \(P_n\), with

\[
\mathbb P(S=s)=\frac1{sD_n}.
\]

Each prime is included independently with probability \(1/(p+1)\). Since coefficient support of \(C_s(X^a)\) is on multiples of \(a\), the target formula becomes the exact identity

\[
\boxed{
e_n=\sum_{a\mid n}\frac1a\,
\mathbb E\!\left[
\mathbf1_{\operatorname{rad}(a)\mid S}
[X^{n/a}]B_S(X)
\right].
}
\tag{1}
\]

Conversely every pair \(a\mid n\), \(s\mid P_n\), \(\operatorname{rad}(a)\mid s\) gives an allowed divisor \(d=as\), so nothing is omitted.

One may use a fixed prime set containing every prime up to 7 for all coefficients through degree 7. Adding a prime \(p\) above the coefficient degree does not change the symmetrized average: for \(p\nmid s\),

\[
C_{sp}(X)=\frac{C_s(X^p)}{C_s(X)}
\equiv C_s(X)^{-1}\pmod{X^p},
\]

and therefore \(B_{sp}\equiv B_s\pmod{X^p}\). Its weight factor cancels with the additional factor in \(D_n\).

## 2. Hand calculation through degree seven

For squarefree \(s\), define

\[
f_k(s)=\prod_{p\mid(s,k)}(1-p).
\]

The Ramanujan logarithmic identity in the existing notes gives
\(\log C_s=-\mu(s)\sum_{k\ge1}f_k(s)X^k/k\). As \(\mu(s)^2=1\) and cosh is even,

\[
B_s(X)=\cosh\left(\sum_{k\ge1}\frac{f_k(s)}kX^k\right).
\]

Put \(t=f_2(s)\), \(u=f_3(s)\), \(v=f_5(s)\). Then \(t^2=1\), \(f_4=t\), \(f_6=tu\). Only the following part of the logarithm is needed for coefficients through degree 7:

\[
L=X+\frac t2X^2+\frac u3X^3+\frac t4X^4+
\frac v5X^5+\frac{tu}{6}X^6+O(X^7).
\]

Under the squarefree divisor distribution, \(t,u,v\) are independent and

\[
\mathbb E[t]=\frac13,\quad
\mathbb E[u]=\frac14,\quad
\mathbb E[u^2]=\frac74,\quad
\mathbb E[v]=\frac16.
\]

Expanding \(\cosh L=1+L^2/2!+L^4/4!+L^6/6!+O(X^8)\) gives:

| n | \([X^n]B_s\) | Squarefree average |
|---:|---|---:|
| 2 | \(1/2\) | \(1/2\) |
| 3 | \(t/2\) | \(1/6\) |
| 4 | \(u/3+1/6\) | \(1/4\) |
| 5 | \(t/3+tu/6\) | \(1/8\) |
| 6 | \(v/5+(u^2+u)/18+17/90\) | \(1/3\) |
| 7 | \(tu/3+tv/10+t/15\) | \(1/18\) |

The degree-one coefficient is zero for every \(s\). Thus, among the \(a>1\) terms in (1), only three nonzero corrections occur through degree 7:

\[
\begin{aligned}
(a,n/a)=(2,2):&\quad
\frac12\mathbb E[\mathbf1_{2\mid S}(1/2)]
=\frac1{12},\\
(a,n/a)=(2,3):&\quad
\frac12\mathbb E[\mathbf1_{2\mid S}(t/2)]
=-\frac1{12},\\
(a,n/a)=(3,2):&\quad
\frac13\mathbb E[\mathbf1_{3\mid S}(1/2)]
=\frac1{24}.
\end{aligned}
\]

The middle equality uses \(t=-1\) when \(2\mid S\). It is the claimed negative entire radical-lift block.

Adding these corrections yields the **full** values:

\[
(e_1,e_2,e_3,e_4,e_5,e_6,e_7)
=
\left(0,\frac12,\frac16,\frac13,\frac18,\frac7{24},\frac1{18}\right).
\tag{2}
\]

## 3. The negative logarithmic coefficient

Write \(U=\sum_{n\ge1}e_nX^n\). Since \(U\) begins in degree 2, only
\(U-U^2/2+U^3/3\) contributes to degree 7 of \(\log(1+U)\). Equation (2) gives

\[
\begin{aligned}
[X^7]\log G_1
&=e_7-e_2e_5-e_3e_4+e_2^2e_3\\
&=\frac1{18}-\frac1{16}-\frac1{18}+\frac1{24}
=-\frac1{48}.
\end{aligned}
\]

Multiplication of logarithmic coefficients by degree gives
\([X^7]XG_1'/G_1=-7/48\).

This is a failure of the specific nonnegative-logarithmic-recurrence mechanism. Positive coefficients of a power series do not imply positive coefficients of its logarithm or logarithmic derivative.

## 4. The constant-term normalization does not remove the obstruction

For any \(c>0\), put \(G_c=c+U\). The same coefficient calculation gives

\[
[X^7]\log(G_c/c)
=
\frac{e_7}{c}
-\frac{e_2e_5+e_3e_4}{c^2}
+\frac{e_2^2e_3}{c^3}
=
\boxed{\frac{8c^2-17c+6}{144c^3}.}
\tag{3}
\]

The numerator is negative between
\((17-\sqrt{97})/16\) and \((17+\sqrt{97})/16\).
In particular, it is negative throughout \([3/2,5/3]\): the quadratic is convex and its endpoint values are \(-3/2\) and \(-1/9\).

Elementary bounds place \(\zeta(2)\) strictly inside this interval:

\[
\frac32
<
\sum_{k=1}^{7}\frac1{k^2}
=\frac{266681}{176400}
<
\zeta(2)
<
\sum_{k=1}^{5}\frac1{k^2}+\int_5^\infty t^{-2}\,dt
=\frac{5989}{3600}
<
\frac53.
\]

Consequently the logarithmic coefficient is also negative for \(c=\zeta(2)\). Equation (3) explicitly handles either chosen normalization; no degree-zero divisor identity is assumed.

## 5. Reproducible exact verification and limits

Run:

```sh
python3 verify_log_obstruction.py
```

The script uses only Python's standard library and exact `Fraction` arithmetic. It computes degrees 1 through 7 in two different ways:

1. The original divisor formula with the truncated products \(C_d\) and \(C_d^{-1}\), using \(M_n=nP_n\) for each degree.
2. The squarefree radical decomposition (1), computing \(B_s\) through the even logarithmic/cosh expansion.

The two lists agree with (2). The script checks the degree-seven logarithm directly and independently computes the logarithmic derivative by formal series division; both yield the stated negative values. It also checks the three whole-block corrections and the rational normalization bounds. `RESULT.json` is the actual successful output.

This is a fixed-degree obstruction to a specified stronger mechanism. It is not an expanding numerical search of the full conjecture. No old integrality helper was rechecked. The full nonnegativity assertion remains unresolved, and no Lean verification has been performed for this note.

## Sources and relation to existing work

The starting normalized formula, Ramanujan identity and previously excluded routes are taken from the existing same-repository notes:

- [NONNEGATIVITY_REDUCTIONS.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md), Git blob `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`.
- [REPEATED_ONES_AND_CORRELATION_BARRIERS.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/REPEATED_ONES_AND_CORRELATION_BARRIERS.md), Git blob `8f59cecca33508c9165bd4ac20875608c3406482`.
- [FOURTH_ORDER_COUNTEREXAMPLE_RECONCILIATION.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/FOURTH_ORDER_COUNTEREXAMPLE_RECONCILIATION.md), Git blob `8aba31cd140bc16fa3b607032144f44245a5b648`.

The radical decomposition, short full-coefficient calculation and route exclusion are derived above. No assertion of historical novelty is made. This audit used public project sources and performed no remote mutation or lease acquisition.
