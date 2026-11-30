# A Fourier obstruction to unrestricted finite-modulus positivity

## Result and boundary

For positive integers \(d\), use the constant-one normalization

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},
\qquad C_1(x)=1-x.
\]

Thus \(C_d=\Phi_d\) for \(d>1\). Define formal power series over the rationals by

\[
P_M(x)=\sum_{d\mid M}\frac{C_d(x)}d,\qquad
R_M(x)=\sum_{d\mid M}\frac1{dC_d(x)},\qquad
S_M(x)=\frac{P_M(x)+R_M(x)}2.
\]

The proposed statement that **every positive modulus \(M\) has
\([x^n]S_M\ge0\) for every \(n\ge2\) is false**. A fixed-modulus,
existential-index counterexample is

\[
\boxed{M=100280245065=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19
                    \cdot23\cdot29\cdot31.}
\]

For this exact \(M\), there exists an integer \(n\) with

\[
M+2\le n\le2M-1,\qquad [x^n]S_M(x)<-\frac{29}{4}<0.
\tag{1}
\]

This packet does **not** compute a particular such \(n\). It proves its
existence by an exact root-of-unity inequality and the triangle inequality.
It does **not** refute the catalogue specialization
\(M=n\prod_{p\le n}p\), nor establish a negative value of the catalogue
sequence. That specialization has additional relationships between its
degree and its modulus, none of which is asserted for the modulus above.
It also does not alter any all-index integrality result.

The mathematical argument below is an ordinary proof with a reproducible
integer-arithmetic certificate for one numerical inequality. It has not
been formalized or kernel-checked in Lean. No novelty claim is made.

## 1. The reciprocal sum is exactly periodic

Assume \(M>1\). The normalization gives

\[
\prod_{d\mid M}C_d(x)=1-x^M.
\]

Consequently

\[
A_M(x):=(1-x^M)R_M(x)
       =\sum_{d\mid M}\frac{1-x^M}{dC_d(x)}
\tag{2}
\]

is a rational polynomial of degree strictly less than \(M\). Indeed, each
quotient is a polynomial of degree \(M-\deg C_d<M\), because every \(C_d\)
has positive degree. Write

\[
A_M(x)=\sum_{r=0}^{M-1}a_r x^r.
\]

Expanding \(1/(1-x^M)\) proves, for every \(t\ge0\) and \(0\le r<M\),

\[
[x^{tM+r}]R_M(x)=a_r.
\tag{3}
\]

Also \(\deg P_M<M\): for \(d>1\),
\(\deg C_d=\varphi(d)<d\le M\), and \(\deg C_1=1<M\).
Thus every negative \(a_r\) gives a negative coefficient of \(S_M\) in the
next period:

\[
[x^{M+r}]S_M(x)=a_r/2.
\tag{4}
\]

At \(x=1\), only the \(d=1\) summand of (2) remains nonzero, and it is
\((1-x^M)/(1-x)\). Therefore

\[
A_M(1)=M,\qquad a_0=\sum_{d\mid M}\frac1d>0.
\tag{5}
\]

The coefficient of \(x\) in \(C_d\) is \(-\mu(d)\), so the coefficient
in its reciprocal is \(\mu(d)\). Since \(M>1\), multiplying by
\(1-x^M\) does not affect this coefficient. Thus

\[
a_1=\sum_{d\mid M}\frac{\mu(d)}d
   =\prod_{p\mid M}\left(1-\frac1p\right)
   =\frac{\varphi(M)}M>0.
\tag{5a}
\]

These identities are exact for every \(M>1\), without any squarefreeness
assumption.

## 2. A necessary Fourier inequality

Let \(\zeta\) be a primitive \(M\)-th root of unity. For each proper divisor
\(d<M\), the denominator \(C_d(\zeta)\) is nonzero, so that summand of (2)
vanishes. The \(d=M\) summand is evaluated by cancelling its simple root:

\[
A_M(\zeta)
=-\frac{\zeta^{M-1}}{C'_M(\zeta)},\qquad
|A_M(\zeta)|=\frac1{|C'_M(\zeta)|}.
\tag{6}
\]

If every coefficient \(a_r\) were nonnegative, the triangle inequality and
(5) would give

\[
|A_M(\zeta)|\le\sum_r a_r=A_M(1)=M.
\]

Hence a necessary condition for coefficientwise nonnegativity of \(A_M\),
and therefore for nonnegativity of the whole periodic tail of \(S_M\), is

\[
\boxed{M|C'_M(\zeta)|\ge1
       \quad\text{for every primitive }M\text{-th root }\zeta.}
\tag{7}
\]

For a quantitative version, if \(M|C'_M(\zeta)|<1/T\) for a real \(T>1\),
then (6) gives \(\sum_r|a_r|>TM\). If
\(N_-=-\sum_{a_r<0}a_r\) is the total negative coefficient mass, (5) gives

\[
M+2N_-=\sum_r|a_r|>TM,
\qquad N_->\frac{(T-1)M}{2}.
\tag{8}
\]

Since there are at most \(M\) coefficients, some \(a_r<-(T-1)/2\).
Equations (5) and (5a) exclude \(r=0,1\). Equation (4) then gives

\[
M+2\le n\le2M-1,\qquad [x^n]S_M<-(T-1)/4
\tag{9}
\]

for some integer \(n\). Taking \(T=30\) yields (1).

## 3. The exact sine product

Set

\[
K=37327641992,\qquad \zeta=\exp(2\pi i K/M).
\]

The exact integer check \(\gcd(K,M)=1\) makes \(\zeta\) primitive. In the
Möbius product for \(C_M\), the factor \(1-x^M\) has a simple zero at
\(\zeta\); every other factor is nonzero there. Differentiation gives

\[
M|C'_M(\zeta)|
=M^2\prod_{\substack{m\mid M\\m>1}}
       \left|1-\exp(2\pi iK/m)\right|^{\mu(m)}
=M^2\prod_{\substack{m\mid M\\m>1}}
       \left(2\sin\frac{\pi r_m}{m}\right)^{\mu(m)},
\tag{10}
\]

where

\[
r_m=\min(K\bmod m,\ m-(K\bmod m)).
\]

All divisors \(m>1\) are odd, and coprimality gives
\(0<r_m<m/2\), so every sine factor is strictly positive. The 1023 factors
split into 511 factors with \(\mu(m)=1\) and 512 with \(\mu(m)=-1\).

The attached exact certificate proves

\[
\frac{26672938146}{10^{12}}
\le M|C'_M(\zeta)|
\le\frac{26672938147}{10^{12}}.
\tag{11}
\]

In particular,

\[
\frac1{40}<M|C'_M(\zeta)|<\frac1{30}<1.
\tag{12}
\]

Equations (6)–(9) now complete the counterexample proof.

## 4. What the numerical certificate proves

`certify_fourier_obstruction.py` uses only the Python standard library.
It uses no floating-point operations, external data, or precomputed values
of trigonometric functions. Its output is `FOURIER_CERTIFICATE.json`.

The scale is \(Q=2^{192}\). The calculation proceeds as follows.

1. It proves an enclosure for \(\pi\) from Machin's identity
   \(\pi=16\arctan(1/5)-4\arctan(1/239)\), using 80-term, even-length
   alternating rational sums. Adding the next positive term gives the upper
   bound for each arctangent. Outward dyadic rounding gives integers
   \(P_-,P_+\) such that \(P_-/Q\le\pi\le P_+/Q\).

2. For each divisor \(m>1\), it encloses \(\pi r_m/m\) by two dyadic
   rationals. At the lower endpoint it bounds the sine by a 40-term,
   even-length Taylor sum and that sum plus the next positive term. Individual
   rational Taylor terms are rounded in the safe direction. The endpoint
   lies in \([0,2)\), so the term magnitudes decrease from the first term.
   The inequality \(|\sin u-\sin v|\le|u-v|\) covers the argument interval.

3. This gives positive integers \(L_m,U_m\) with
   \(L_m/Q\le2\sin(\pi r_m/m)\le U_m/Q\). Every one of the 1023 intervals
   is stored in the JSON file. Products with negative exponents are bounded
   by reversing their endpoint choices.

4. There is one more negative-exponent factor than positive-exponent factor.
   If \(N_-^{*},N_+^{*}\) are the products of lower and upper integers for
   positive-exponent factors, and \(D_-^{*},D_+^{*}\) are the corresponding
   products for negative-exponent factors, the full expression is enclosed by

   \[
   \frac{M^2Q N_-^{*}}{D_+^{*}}
   \le M|C'_M(\zeta)|
   \le\frac{M^2Q N_+^{*}}{D_-^{*}}.
   \]

   Both inequalities in (12) and the shorter rational enclosure (11) are
   checked by exact integer multiplication and comparison. No decimal or
   logarithmic comparison determines the verdict.

Machin's identity can itself be checked algebraically: if
\(a=\arctan(1/5)\), then \(\tan(4a)=120/119\), and
\(\tan(4a-\arctan(1/239))=1\). The angle lies in \((0,\pi/2)\), giving
\(4a-\arctan(1/239)=\pi/4\).

Reproduce the certificate from the repository packet directory with:

```sh
PYTHONDONTWRITEBYTECODE=1 python certify_fourier_obstruction.py
```

The certificate source hash and artifact hashes are recorded in
`ARTIFACTS.json`; the generated JSON also records its source hash. The
integer-product hashes in the JSON identify the large exact bounds without
printing the approximately 100-kilobit product integers.

### Discovery versus verification

The root \(K/M\) was selected by a heuristic floating-point Fourier probe
at this one structured modulus. It tested 2048 primitive-root numerators
using pseudorandom seed 105, and evaluated the logarithm of the product in
(10). That probe supplied a candidate only. None of its floating-point
values is an input to the certificate or needed for the proof. The
certificate recomputes the selected root's strict inequality from integers.
There was no scan of the roughly \(10^{11}\) polynomial coefficients.

## 5. A small exact discriminator: why the weights cannot be dropped

A separate, small calculation rejects an earlier sufficient route that
would require nonnegative coefficients of the unweighted divisor sums.
At \(M=105\), degree 7, exact truncated Möbius products give:

| \(d\) | \([x^7]C_d\) | \([x^7]C_d^{-1}\) |
|---:|---:|---:|
| 1 | 0 | 1 |
| 3 | 0 | -1 |
| 5 | 0 | 0 |
| 7 | 0 | 1 |
| 15 | -1 | -1 |
| 21 | 0 | -1 |
| 35 | 1 | -1 |
| 105 | -2 | 0 |

Both unweighted sums have coefficient \(-2\), as does their paired
average. In contrast, the actual weighted expressions satisfy

\[
[x^7]P_{105}=-\frac2{35},\qquad
[x^7]R_{105}=\frac23,\qquad
[x^7]S_{105}=\frac{32}{105}>0.
\]

The table is stored in `UNWEIGHTED_105.json`. It was also independently
recomputed from the polynomial-to-reciprocal coefficient recursion. This
small example discriminates the weighted and unweighted routes; it is
separate from the fixed-modulus existential counterexample above.

For completeness, if \(U_e=\sum_{d\mid e}C_d^{-1}\), the exact identity

\[
M R_M=\sum_{e\mid M}\varphi(M/e)U_e
\]

follows by interchanging the sums and using
\(\sum_{e:\,d\mid e\mid M}\varphi(M/e)=M/d\). Its positive weights do
not make it a positivity proof because \(U_{105}\) has the displayed
negative coefficient.

## 6. Lineage and scope

This is isolated support research for the public
`tharunekam/open-math-agents` repository. It continues the sign investigation
after the previously documented fourth-order and all-even-part group
obstructions; it does not modify their frozen sources or evidence. The
earlier fourth-order packet was published at commit
`4b975a949271ed3f354c75fb25891e224b587d54`, under
`research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample/`.
The present Fourier argument concerns a different, stronger unrestricted
finite-modulus statement. No external project source, private repository,
or unpublished third-party mathematics was used.

The general sign question at the catalogue's prescribed modulus remains
open in this packet. The useful conclusion is that a proof cannot proceed
by asserting positivity of \(S_M\) for all positive \(M\) and all degrees.
