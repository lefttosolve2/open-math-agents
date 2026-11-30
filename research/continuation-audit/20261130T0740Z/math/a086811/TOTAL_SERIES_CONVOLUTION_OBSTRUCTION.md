# A086811: an obstruction to convolution constructions for the total average

Scope: complementary mathematical research in `tharunekam/open-math-agents`.
No live worker branch, catalog target, checker, workflow, or submission was changed.
This is an ordinary exact proof with a small rational-arithmetic certificate; it
has not been formalized in Lean. It does not prove or refute full nonnegativity.
No originality claim is made.

## Result

Let `e_n` be the complete normalized A086811 average, with every even logarithmic
order included, and define the formal series

\[
E(x)=\sum_{n\ge2}e_nx^n,\qquad G(x)=1+E(x).
\]

**Theorem.** For every integer `m >= 2`, there is no formal power series
`H(x)` with nonnegative real coefficients and `H(x)^m = G(x)`.

This eliminates a class of constructions for the **total** series; the conclusion
does not come from a negative individual partition or fixed-order component.
The obstructions are explicit:

| Root | Negative coefficient |
|---|---|
| `G^(1/2)` | degree 22: `-213925486319 / 215258392166400` |
| `G^(1/3)` | degree 11: `-181 / 104976` |
| `G^(1/m)`, every `m >= 4` | degree 7: `alpha(3alpha-1)(alpha+3)/144`, where `alpha=1/m` |

The choice of constant coefficient and scaling matters. The natural historical
arithmetic-mean series has a different tail normalization:

\[
G_{\rm mean}(x)=1+\frac6{\pi^2}E(x).
\]

For this series, a separate proof below shows that the logarithm has a negative
degree-seven coefficient and the hundredth root has a negative degree-seven
coefficient. Thus it also cannot have nonnegative formal roots of every order.
The claim excluding *every* integer root applies to `G`, not to `G_mean`.

## Exact definition and source alignment

For `n >= 2`, use

\[
M_n=n\prod_{p\le n}p,\quad D_n=\prod_{p\le n}(1+1/p),\quad
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},
\]

where the products over `p` range over primes. The existing project reduction is

\[
e_n=\frac1{2D_n}\sum_{d\mid M_n}\frac{[x^n](C_d+C_d^{-1})}{d}.
\tag{1}
\]

This is the complete expression whose sign is unresolved. The permitted prime
`q>n` has already been removed by the established cyclotomic identity; no new
integrality assumption or identity is introduced here.

Gallot, Moree and Hommersom give the corresponding arithmetic-average formula
in Theorem 4 and list `e_1,...,e_20` in Table 2. Their normalization is
`M(a_N(n)) = 6 e_n / pi^2`, accounting for `G_mean` above. The required first
values are

\[
e_1=0,\quad e_2=\frac12,\quad e_3=\frac16,\quad
e_4=\frac13,\quad e_5=\frac18,\quad e_6=\frac7{24},\quad e_7=\frac1{18}.
\tag{2}
\]

The attached certificate independently recomputes (1) through degree 22 and
agrees with every entry of their Table 2, including its corrected `e_10` and
`e_16`. The definition `G(0)=1` is stated explicitly; it is not an assertion that
the historical scaled average at degree zero equals one.

## Degree-seven identity for arbitrary powers

Since `E` starts in degree two, only the first three terms of the formal binomial
expansion contribute to degree seven. Equation (2) gives

\[
[x^7]E=\frac1{18},\qquad
[x^7]E^2=2(e_2e_5+e_3e_4)=\frac{17}{72},\qquad
[x^7]E^3=3e_2^2e_3=\frac18.
\]

Consequently, for every real `alpha`,

\[
\begin{aligned}
[x^7]G^\alpha
&=\frac\alpha{18}+\binom\alpha2\frac{17}{72}
  +\binom\alpha3\frac18\\
&=\boxed{\frac{\alpha(3\alpha-1)(\alpha+3)}{144}}.
\end{aligned}
\tag{3}
\]

It is strictly negative when `0<alpha<1/3`. In particular, it excludes every
integer root of order at least four. It also gives directly

\[
\boxed{[x^7]\log G=-\frac1{48}}.
\tag{4}
\]

Equation (4) rules out writing `G=exp(B)` with `B(0)=0` and all positive-degree
coefficients of `B` nonnegative. Positivity on the real interval is not used.

## The cube root and square root

For the cube root, the first potentially negative coefficient after the
degree-seven zero occurs at degree eleven. The necessary additional values are

\[
e_8=\frac7{24},\quad e_9=\frac{19}{144},\quad
e_{10}=\frac{31}{160},\quad e_{11}=\frac1{16}.
\]

The coefficients of `E^k` at degree eleven, for `k=1,...,5`, are respectively

\[
\frac1{16},\quad\frac{293}{864},\quad\frac{109}{288},\quad
\frac{103}{432},\quad\frac5{96}.
\]

Using `binom(1/3,k)` therefore yields

\[
[x^{11}]G^{1/3}
=\frac1{48}-\frac{293}{7776}+\frac{545}{23328}
-\frac{1030}{104976}+\frac{110}{69984}
=\boxed{-\frac{181}{104976}}.
\tag{5}
\]

For the square root, write `G^(1/2)=sum h_n x^n`. The unique coefficients satisfy

\[
h_0=1,\qquad
h_n=\frac12\left(e_n-\sum_{i=1}^{n-1}h_i h_{n-i}\right).
\tag{6}
\]

The complete exact values of `e_0,...,e_22` and `h_0,...,h_22` are in
`EXACT_CERTIFICATE.json`; here `e_0=1` is the coefficient of `G`, not the
historical scaled-average convention. In particular,

\[
e_{21}=\frac{8207}{120960},\qquad e_{22}=\frac{8467}{95040},\qquad
\sum_{i=1}^{21}h_i h_{22-i}=\frac{891134719789}{9784472371200}.
\]

Substitution into (6) gives

\[
\boxed{h_{22}=-\frac{213925486319}{215258392166400}<0}.
\tag{7}
\]

All earlier coefficients of this square root are nonnegative. Equations
(3), (5), and (7) cover every integer `m>=2`. If a nonnegative `H` obeyed
`H^m=G`, its constant coefficient would be one, and recursive coefficient
comparison would force `H=G^(1/m)`. This proves the theorem.

## The natural arithmetic-mean normalization

For a positive real `c`, put `G_c=1+cE`. The same calculation gives

\[
[x^7]\log G_c=\frac{c(6c^2-17c+8)}{144},
\tag{8}
\]

and

\[
[x^7]G_c^\alpha
=\frac{\alpha c}{144}
\left(8+17c(\alpha-1)+3c^2(\alpha-1)(\alpha-2)\right).
\tag{9}
\]

Take `c=6/pi^2`. The elementary bounds `3<pi<22/7` imply

\[
\frac{147}{242}<c<\frac23,\qquad c>\frac35.
\]

The quadratic `6c^2-17c+8` decreases on `[3/5,2/3]` and is `-1/25` at `3/5`.
Thus (8) gives the strict bound

\[
\boxed{[x^7]\log G_{\rm mean}<-\frac1{6000}<0}.
\tag{10}
\]

An explicit forbidden root avoids any limiting argument. At `alpha=1/100`,
the bracket in (9) decreases on `[147/242,2/3]`; its value at the lower endpoint
is `-2257043/53240000`. Both the bracket and the full coefficient remain
negative for larger `c` in that interval. Hence

\[
\boxed{[x^7]G_{\rm mean}^{1/100}
<-\frac{110595107}{61843584000000}<0}.
\tag{11}
\]

The negative logarithmic coefficient rules out a nonnegative connected-weight
exponential construction for this natural normalization. The negative hundredth
root rules out a representation admitting nonnegative convolution roots of
every integer order. Neither conclusion rules out all probability models,
dependent constructions, or products of different nonnegative factors.

## Reproduction and trust boundary

Run `python total_obstruction.py` in this directory. It uses the Python standard
library and exact integers and fractions throughout, including integer prime
enumeration. Runtime is below one second in this environment.

The script checks **3,779 divisor cases** across degrees 2 through 22 in two
different ways:

1. Compute the Ramanujan sums by their prime-power formula, then use the exact
   Newton recurrences for coefficients of `C_d` and `C_d^-1`.
2. Independently multiply the finite Euler factors `(1-x^j)^mu(d/j)` and their
   reciprocals, truncated at the required degree.

Every pair of integer coefficients agrees. The normalizer in (1) is computed
exactly for each degree. Fractional powers are then computed using both the
differential recurrence `G H'=alpha G' H` and the independent finite binomial
expansion; the complete coefficient arrays agree. The certificate includes the
published-table cross-check and both explicit root obstructions.

These finite calculations prove obstructions to stronger proposed mechanisms.
They are not an extension of the existing degree-34 positivity theorem, do not
replace the full sign problem, and do not claim a new catalog closure.

## Implication for the active sign work

A strategy that tries to build the complete normalized series by repeating one
nonnegative component cannot work. The simple exponential construction from
nonnegative connected contributions also fails, including for the actual
arithmetic-mean normalization. A viable probability or representation argument
must allow a different structure, such as correlated contributions or distinct
factors, and must still account for the complete average. Existing aggregate
prime-extension and cross-order compensation work is unaffected.

## Sources

- Gallot, Moree and Hommersom, *Value distribution of cyclotomic polynomial
  coefficients*, arXiv:0803.2483, Table 2 and Theorem 4:
  <https://arxiv.org/pdf/0803.2483>.
- Exact project coefficient reduction, immutable source:
  <https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md>.
- Read before this investigation: current control continuation:
  <https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/docs/CONTINUATION_20261130.md>.

The source definitions and published values are existing mathematics. The
explicit formal-power consequences above were derived and checked in this
complementary investigation; no literature-priority claim is made.
