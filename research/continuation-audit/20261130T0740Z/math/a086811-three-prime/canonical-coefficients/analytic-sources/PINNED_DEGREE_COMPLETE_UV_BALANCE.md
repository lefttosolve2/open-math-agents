# Degree-complete U/V balance and a negative prime-power correction

## Result and scope

This note gives an exact factorization of the degree-complete squarefree
average by conditioning only on the primes at most the square root of the
coefficient degree. Every prime up to that degree remains in the model.
It then evaluates the single predetermined degree 77, already singled out
by the individual `U_1155` obstruction. At this degree the completed
squarefree U/V balance is strictly positive, although its U first
difference is negative. The additional prime-power correction prescribed
by the catalogue is negative, namely `-71/66528`; the full coefficient
remains positive.

The factorization and the conditional-prime formulas below hold in their
stated generality. The positive numerical conclusion concerns degree 77
only. No all-index inequality, new positive range, Lean check, or
literature novelty is asserted. General nonnegativity has not been proved
by this work.

## 1. The exact degree-complete averages

For positive `d`, use the established constant-one normalization

\[
C_d(x)=\prod_{e\mid d}(1-x^e)^{\mu(d/e)},\qquad C_1=1-x,
\qquad H_d=(C_d+C_d^{-1})/2-1.
\]

For squarefree `d`, put

\[
R_d=C_d^{\mu(d)}=\prod_{e\mid d}(1-x^e)^{\mu(e)},\qquad
U_d=R_d/(1-x),\qquad F_d=R_d^{-1}.
\tag{1}
\]

Thus `H_d=(R_d+F_d)/2-1`. Let

\[
\Pi_n=\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p).
\]

Choose a squarefree divisor `D` of `Pi_n` with independent prime
inclusion probabilities `1/(p+1)`. Its exact probability is

\[
\Pr(D=d)=\frac{1}{dD_n}
=\frac{\prod_{p\le n,\ p\nmid d}p}{\prod_{p\le n}(p+1)}.
\tag{2}
\]

Write `Rbar_n=E[R_D]`, `V_n=E[F_D]`, and `Ubar_n=E[U_D]`.
The subscript on these series specifies the cutoff. For any prime
`p` not dividing squarefree `d`,

\[
R_{dp}(x)=R_d(x)/R_d(x^p),\qquad
F_{dp}(x)=F_d(x)/F_d(x^p).
\tag{3}
\]

Consequently, adjoining a prime greater than a coefficient degree
does not change that coefficient of any of these three averages.
We may therefore consistently write

\[
u_k=[x^k]\overline U_n,\qquad v_k=[x^k]V_n\quad(n\ge k),
\qquad r_k=u_k-u_{k-1}=[x^k]\overline R_n,
\]

where `u_(-1)=0`. All three constant coefficients are one. In particular,
the `u_(n-1)` used at cutoff `n` is exactly the stabilized coefficient at
its own degree, not a coefficient taken from an incompatible modulus.

Define the complete squarefree mean

\[
h_n=\frac1{D_n}\sum_{d\mid\Pi_n}\frac{[x^n]H_d}{d}.
\]

For `n>=1`,

\[
\boxed{2h_n=u_n-u_{n-1}+v_n.}
\tag{4}
\]

The sought squarefree inequality is precisely
`u_n+v_n>=u_(n-1)`. Neither separate positivity of `u_n,v_n` nor
positivity at a smaller fixed prime set proves it.

## 2. A square-root core factorization retaining every prime

Fix a degree `n>=1`. Split the primes at most `n` into a small set `S`
and a large set `T`, with the condition that any two distinct primes in
`T` have product greater than `n`. Taking
`S={p:p<=floor(sqrt(n))}` suffices. Larger thresholds are allowed.

Condition on the selected small-prime product `b`. If `a` is the
selected large-prime product, the finite divisor identity is

\[
R_{ba}(x)=\prod_{f\mid a}R_b(x^f)^{\mu(f)}.
\]

For every divisor `f` containing two or more large primes, `f>n`, so
`R_b(x^f)` equals one modulo `x^(n+1)`. Hence

\[
R_{ba}(x)\equiv R_b(x)\prod_{p\mid a}F_b(x^p),\qquad
F_{ba}(x)\equiv F_b(x)\prod_{p\mid a}R_b(x^p)
\pmod{x^{n+1}}.
\tag{5}
\]

This argument uses products of large primes, not sums. Terms arising
from two different substitutions whose degrees add to at most `n` are
retained when the factors in (5) are multiplied.

Average the independent choices of large primes. With
`D_S=prod_(p in S)(1+1/p)`, this proves

\[
\boxed{
\begin{aligned}
\overline R_n(x)&\equiv
\sum_{b\mid\prod_{p\in S}p}\frac{R_b(x)}{bD_S}
\prod_{p\in T}\frac{p+F_b(x^p)}{p+1},\\
V_n(x)&\equiv
\sum_{b\mid\prod_{p\in S}p}\frac{F_b(x)}{bD_S}
\prod_{p\in T}\frac{p+R_b(x^p)}{p+1}
\pmod{x^{n+1}}.
\end{aligned}}
\tag{6}
\]

The first average divided by `1-x` also gives `Ubar_n` through degree
`n`. Every prime in `T` appears in both products with its exact
probability and denominator. Formula (6) is a finite weighted
decomposition, not a factorization of the expectation of an exponential
into independent logarithmic terms.

It also has an exact conditional version. If a prescribed set of primes
must be selected, restrict the small cores accordingly and normalize only
the remaining random small choices. For a forced large prime `p`, replace
`(p+F_b(x^p))/(p+1)` by `F_b(x^p)` in the first line, and replace its
dual factor by `R_b(x^p)` in the second line. Primes greater than `n`
are inert for these coefficient averages, even when forced.

No sign is assigned to individual cores or individual factors. The
degree-77 certificate in fact contains negative core contributions.

## 3. Conditional prime inclusion and the exact power correction

Let `h_m[A]` denote the degree-`m` mean of `H_D` in the degree-complete
squarefree model, conditional on including the primes in the set `A`.
Primes of `A` greater than `m` may be omitted from this conditional
coefficient, by (3). Their inclusion probabilities must still be retained
if the conditional mean is multiplied by a probability coming from a
larger cutoff.

First, define the stabilized signed coefficient

\[
t_k=\frac12[x^k](\overline R_k-V_k).
\]

For a prime `p` and `p<=m<2p`, condition on a random squarefree divisor
`d` built from the other primes at most `m`. Every `R_d` has first
coefficient `-1`, and every `F_d` has first coefficient `+1`. Equations
(3) therefore imply

\[
H_{dp}(x)\equiv H_d(x)+\tfrac12x^p(R_d(x)-F_d(x))
\pmod{x^{2p}}.
\]

Since `m-p<p`, omitting `p` does not change the needed signed mean.
If `h_m^0` is the mean conditional on excluding `p`, then

\[
h_m[\{p\}]=h_m^0+t_{m-p},\qquad
h_m=h_m^0+\frac{t_{m-p}}{p+1}.
\]

Thus the forced-prime recurrence is

\[
\boxed{h_m[\{p\}]=h_m+\frac{p}{p+1}t_{m-p}
\quad(p\le m<2p).}
\tag{7}
\]

It includes the boundary `m=p`: `t_0=0`, so forcing `p` has no effect
there. At `m=p+1`, the change from the unconditioned mean is
`-p/(p+1)`, since `t_1=-1`. Conditioning is not positivity preserving.

Now distinguish the full catalogue mean

\[
e_n=\frac1{D_n}\sum_{d\mid n\Pi_n}\frac{[x^n]H_d}{d}
\quad(n\ge2)
\tag{8}
\]

from its squarefree part `h_n`. The established prime-power substitution
is `C_d(x)=C_rad(d)(x^(d/rad(d)))`. Put `a=d/rad(d)` and
`r=rad(d)`. A contribution at degree `n` requires `a|n`. Conversely,
every pair

\[
a\mid n,\quad r\mid\Pi_n,\quad \operatorname{rad}(a)\mid r
\]

corresponds to exactly one such `d=ar` dividing `n*Pi_n`.
Applying the probability (2) to the restriction on `r` gives the exact
conditional form of the existing prime-power accounting:

\[
\boxed{
e_n=\sum_{a\mid n}
\frac{h_{n/a}[\{p:p\mid a\}]}{a\prod_{p\mid a}(p+1)}.}
\tag{9}
\]

The product in the denominator includes all primes dividing `a`,
including any larger than the lower degree `n/a`. Formula (9) isolates
what must be added to (4); it does not assert that those additions are
nonnegative. At a prime index `q`, its only extra term has degree one
and is zero, so `e_q=h_q`.

## 4. One completed U/V payment at degree 77

The chosen degree is the same degree where the previously reviewed
individual series has `[x^77]U_1155=-6`. That fixed-modulus calculation
does not supply any of the following completed averages.

Here the full prime list is

\[
2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73.
\]

Using (6) with threshold 8 gives 16 small cores; using threshold 13 gives
64 small cores. Both computations give the same exact endpoint:

| Quantity | Exact value |
| --- | --- |
| `u_77` | `213395156462250709/357761359407513600` |
| `u_76` | `11031711098624087/17036255209881600` |
| `v_77` | `12084190197061991/71552271881502720` |
| `u_77-u_76` | `-9135388304427559/178880679703756800` |
| `h_77` | `78200694575983/1327500405964800` |

In particular,

\[
0<u_{76}-u_{77}<\frac1{18},\qquad v_{77}>\frac16.
\]

This is an actual payment of a negative U difference by the completed
V coefficient, and yields

\[
u_{77}+v_{77}-u_{76}
=\frac{78200694575983}{663750202982400}>\frac19,
\qquad h_{77}>\frac1{18}.
\tag{10}
\]

The integer-weight denominator used in the certificate is exactly

\[
\prod_{p\le77}(p+1)=196903470184074563674963968000.
\]

The certificate records all 16 weighted core numerators for threshold 8,
so their signed sum and every normalizing factor remain reviewable.
They are not all nonnegative; formula (6) has not supplied a general
positive-core decomposition.

## 5. A negative correction at the prescribed catalogue modulus

At degree four, only primes 2 and 3 matter for the signed mean.
Their four divisors have probabilities `1/2,1/4,1/6,1/12`.
The `R` coefficients at degree four are respectively `0,1,-1,0`, and
the `F` coefficients are `1,0,0,-1`. Hence

\[
r_4=\frac1{12},\qquad v_4=\frac5{12},\qquad t_4=-\frac16.
\]

The small complete squarefree means are `h_11=1/16` and `h_7=1/18`.
The certificate verifies these needed values by literal finite divisor
sums; it does not infer them from a numerical pattern. Formula (7) with
`p=7,m=11` now gives

\[
h_{11}[\{7\}]=\frac1{16}+\frac78\left(-\frac16\right)
=-\frac1{12}.
\tag{11}
\]

Equivalently, the mean excluding 7 is `1/12`, and the forced mean is
`1/12-1/6`. This is a negative conditional mean at a complete prime
cutoff, rather than an unrelated fixed-modulus tail example.

Apply (9) to `77=7*11`. The dilation 7 contributes

\[
\frac{h_{11}[\{7\}]}{7(7+1)}=-\frac1{672}.
\]

For dilation 11, forcing prime 11 is inert at degree 7, so the term is

\[
\frac{h_7[\{11\}]}{11(11+1)}=\frac1{2376}.
\]

Dilation 77 has degree one and contributes zero. Therefore

\[
\boxed{e_{77}-h_{77}=-\frac1{672}+\frac1{2376}
=-\frac{71}{66528}<0.}
\tag{12}
\]

The exact full coefficient is nevertheless

\[
\boxed{e_{77}=\frac{5912364907323491}{102217531259289600}>0.}
\tag{13}
\]

Even the coarse bound (10) pays this correction:
`e_77>1/18-71/66528=3625/66528>0`.
This proves the stated single point, while refuting the auxiliary claim
that prime-power corrections are always nonnegative at the prescribed
degree-complete catalogue modulus.

## 6. What is still required

For the squarefree problem, a general proof still has to control the sum
of the signed cores in (6), equivalently `v_n>=u_(n-1)-u_n`.
The factorization retains all the degree-relevant primes but gives no
universal sign to those core terms. For the catalogue, (9) adds
conditional lower-degree means, which can be negative by (11).
Thus squarefree positivity alone would still need an aggregate estimate
for these exact corrections. No fixed-modulus positivity assumption or
replacement of an average of inverses by an inverse of an average is used.

## Sources, bounded verification, and provenance

- The squarefree U/V definitions and fixed degree-77 motivation are from
  the frozen same-project
  [three-prime and four-prime packet](../squarefree-geometric-products/THREE_PRIME_POSITIVITY_AND_FOUR_PRIME_OBSTRUCTION.md),
  SHA256 `61a81f09b87f0b95ef7d4e4f524f618695111bb10f7fbed9089d01f09f64518a`.
- The established power substitution, its recurrence, and the catalogue
  normalization are in w10's
  [PRIME_POWER_REDUCTION.md](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md),
  Git blob `a8488c1f7368f445ae8786fca6dc0e11b81f21ef`.
- The opposite-exponent mixture and its correlation limitation are
  already recorded in w07's
  [REPEATED_ONES_AND_CORRELATION_BARRIERS.md](https://github.com/tharunekam/open-math-agents/blob/75fe60b44c9b73913f62e6a7142aade8dd1f9cc0/research/math-fleet/workers/w07/runs/20261130T035513Z/math/REPEATED_ONES_AND_CORRELATION_BARRIERS.md),
  Git blob `8f59cecca33508c9165bd4ac20875608c3406482`.
- The recent prime-extension identity is preserved in the separate
  [prime-extension packet](../prime-extension/PRIME_EXTENSION_IDENTITY.md),
  SHA256 `c8af3001f034d4c960841123b075f5db3d3aa7b26bf5057dacc7ccca7fca8022`.
  Formula (7) gives its conditional squarefree form with prime 2 retained.

`verify_completed_degree_77.py` uses integer truncated series and exact
rational arithmetic. It computes degree 77 through two different small
core cutoffs, checks the needed small conditional means by literal
`C_d`/`C_d^-1` divisor sums, and records the exact values above in
`COMPLETED_DEGREE_77_RESULT.json`. Intermediate coefficient arrays are
needed for multiplication; no degree or modulus search, new range claim,
remote mutation, or native compiler run occurs. The only project sources
are in `tharunekam/open-math-agents`. `SOURCE_REFRESH.json` records the
unchanged exact w07/w10 heads consulted before this work. `MANIFEST.json`
binds the final files for independent review; this is an author's packet,
not self-certification.
