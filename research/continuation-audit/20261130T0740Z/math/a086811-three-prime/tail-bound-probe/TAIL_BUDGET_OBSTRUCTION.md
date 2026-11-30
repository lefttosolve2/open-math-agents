# A pointwise lower-degree budget fails for the signed prime tail

Status: an exact author calculation with a portable two-target checker.
Independent review is separate. This packet refutes a proposed
comparison for the tail argument; it does not refute canonical
nonnegativity or the primary paper's signed-mean conjecture.

## 1. The precise quantities and candidate

Let e_n be the complete canonical coefficient, with the normalization
and all prime-power corrections fixed in the independently reviewed
`../canonical-coefficients/CANONICAL_INTERVAL_512.json`.
Let h_n be its complete squarefree counterpart from the same file.

The different quantity f_n is the signed mean from
[Gallot–Moree–Hommersom, arXiv:0803.2483v1](https://arxiv.org/pdf/0803.2483v1),
Theorem 6:

\[
 f_n=\zeta(2)\lim_{X\to\infty}\frac1X
                \sum_{m\le X}\mu(m)[x^n]\Phi_m(x).
\]

It is not the primitive gcd-one coefficient refuted in the earlier
degree-196 packet. Theorem 6 gives the exact finite expression

\[
 f_n=\frac1{2\prod_{p\le n}(1+1/p)}
       \sum_{d\mid\prod_{p\le n}p}
       \frac{\mu(d)([x^n]C_d-[x^n]C_d^{-1})}{d}.           \tag{1}
\]

Here C_1=1-x and C_d is the primary source's modified cyclotomic
polynomial. For even n>=2, pairing d and 2d yields

\[
 f_n=\frac1{6Z_n}\sum_{d\mid P_n}
       \frac{\mu(d)([x^n]C_d-[x^n]C_d^{-1})}{d},
 \quad P_n=\prod_{3\le p\le n}p,\quad
 Z_n=\prod_{3\le p\le n}(1+1/p).                        \tag{2}
\]

Indeed C_{2d}(x)=C_d(-x), including d=1 in this convention. At even
degree the coefficient difference is unchanged, whereas mu(2d)=-mu(d).
The paired numerator is one half the odd-divisor sum, and the full
normalizer is (3/2)Z_n. Together with the factor 1/2 in (1), this is
exactly the positive factor 1/(6Z_n) in (2).

The prime-tail checkpoint identifies f_{q-p}/(p+1) as the correction
from primes q/2<p<q. A possible pointwise induction input was

\[
 -f_k\le e_k\qquad\text{for all even }k\ge2.             \tag{3}
\]

This was a candidate introduced for the present tail argument, not a
claim attributed to the primary paper. The calculation below disproves
(3), even with its right side replaced by 2e_k. Replacing it by h_k
also fails.

## 2. Exact counterexample at 106

The signed mean is

\[
 f_{106}=-\frac{19532733987592765141}{223243088270288486400}.
\]

The independently reviewed canonical coefficient is

\[
 e_{106}=\frac{28769568774539206967}{788792245221685985280}>0.
\]

Their exact comparisons are

\[
 e_{106}+f_{106}
   =-\frac{2695050757697894857}{52820909278237900800}<0,
\]

\[
 2e_{106}+f_{106}
   =-\frac{172147838106240343463}{11831883678325289779200}<0,
\]

\[
 h_{106}+f_{106}
   =-\frac{3860273013990629}{142374418539724800}<0.         \tag{4}
\]

Thus neither e_k, twice e_k, nor h_k can serve as that universal
pointwise budget for -f_k. Any universal bound -f_k<=c e_k would need
at least

\[
 c\ge\frac{1035234901342416552473}{431543531618088104505}>2.
\]

There is no claim that this necessary constant is sufficient.

The signed kernel at 106 actually occurs in the canonical prime-tail
formula: q=233 and p=127 are primes, q/2<p<q, and q-p=106. Its weight
there is 1/128. The example therefore concerns a kernel used by the
proposed proof, not an index excluded from that formula.

## 3. A second targeted check, without another interval

The targets 106 and 466 were selected from already known small even
values of e_n in the frozen interval. No new interval was computed.
At 466 the exact result is

\[
 f_{466}=-\frac{
 1802077519587883289811926884390896275572713602349732775751870533862823183206893
 }{
 30257545030622019208793465520148171908894381952949561833041039561987194880000000
 }.
\]

The JSON records the exact reviewed e_466, the reproduced h_466,
and negative exact values of e_466+f_466, 2e_466+f_466, and
h_466+f_466. Here the kernel occurs at the prime pair q=953, p=487.
Only those integers' primality and their relation to the kernel are
checked; no full e_953 computation or sign claim is made.

The two signed means remain negative and greater than -1/6. That
two-target observation proves no universal bound of either kind.
The source's open problem P3 asks whether f_n is always negative;
the present results are consistent with it and do not settle it.

## 4. Exact evaluation, with every prime retained

The implementation credits and uses the pre-existing degree-complete
U/V factorization in
`../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md`,
SHA256 `f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727`,
from repository commit `b08702192719d7539f333f5aa3bb0af4f3ea2413`.
No new factorization or all-index bound is claimed.

For squarefree odd d put

\[
 R_d=C_d^{\mu(d)}=\prod_{j\mid d}(1-x^j)^{\mu(j)},\qquad
 F_d=R_d^{-1}.
\]

Then mu(d)(C_d-C_d^{-1})=R_d-F_d. Give d the exact probability
1/(d Z_n), equivalently select each odd prime p<=n independently
with probability 1/(p+1). Formula (2) becomes

\[
 f_n=\frac16[x^n]\mathbb E(R_d-F_d),\qquad
 h_n=\frac12[x^n]\mathbb E(R_d+F_d)\quad(n\text{ even}).  \tag{5}
\]

Set B=floor(sqrt(n)). For a chosen small core b supported on odd
primes at most B, every product of two larger primes exceeds n.
Consequently the conditional expectations through degree n are

\[
 \mathbb E(R_d\mid b)=R_b(x)
       \prod_{B<p\le n}\frac{p+F_b(x^p)}{p+1},\qquad
 \mathbb E(F_d\mid b)=F_b(x)
       \prod_{B<p\le n}\frac{p+R_b(x^p)}{p+1}.            \tag{6}
\]

Every larger prime appears with its exact selection probability; none
is omitted merely because it lies above the square root. All powers
of x that can affect the target coefficient are retained. Formula
(1) itself is squarefree because of the Mobius factor in the mean;
it requires no omitted prime-power correction. The e_n used for the
comparison is the full corrected coefficient from the earlier packet.

The script expands integer core Euler products and the integer
numerators of the mixtures in (6), keeping a common positive integer
denominator. There are 8 small cores at 106 and 128 at 466. The
independent existing h_n values are reproduced exactly from the plus
sign in (5), checking the normalizer and complete prime accounting
alongside the newly calculated minus sign. The output records every
core digest, the prime sets, exact expectation coefficients, and all
comparison fractions. No floating-point arithmetic is used.

## 5. What remains available for the actual sign proof

The failed input is pointwise. It does not disprove a cumulative
inequality after averaging different f_{q-p} with their actual
weights, nor the comparison with the full small-prime coefficient
G_q in the checkpoint. Those are different obligations; their terms
may compensate. The original e_106 and e_466 remain positive, and
no original sign conjecture is refuted here.

Reproduce with `python targeted_signed_mean.py`. It deterministically
writes only `TARGETED_SIGNED_MEAN.json`. The reviewed canonical input
is bound to SHA256
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`.
All older author and review files remain unchanged.
