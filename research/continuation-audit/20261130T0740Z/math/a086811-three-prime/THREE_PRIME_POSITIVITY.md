# Complete divisor-average positivity with at most three odd primes

Status: ordinary mathematical argument with an exact finite certificate. No
Lean theorem or catalogue acceptance is claimed. This packet is separate from
the previously reviewed convolution-root obstruction.

## 1. Statement, normalization, and scope

Work in the formal power-series ring Q[[x]]. Define

\[
C_1(x)=1-x,\qquad C_d(x)=\Phi_d(x)\quad(d>1),
\]

where Phi_d is the standard cyclotomic polynomial. Equivalently, for every
positive integer d,

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)}.
\]

Every C_d has constant coefficient 1, so its formal reciprocal exists. Put

\[
h_d(k)=[x^k]\frac{C_d(x)+C_d(x)^{-1}}2,\qquad
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},\qquad
s_M(k)=[x^k]S_M(x).
\]

**Theorem.** For every positive odd integer M having at most three distinct
prime factors, and every integer n>=2,

\[
\boxed{s_M(n)\ge\frac1{105}>0.}
\]

The exponents of the prime factors of M and the coefficient degree n are
unbounded. The bound is a convenient uniform bound, not a claimed sharp one.

**Corollary with one factor of 2.** For every such odd M and every n>=2,

\[
\boxed{s_{2M}(n)\ge\frac1{210}>0.}
\]

Arbitrary additional powers of 2 are not part of the corollary.

This concerns the complete sum C_d+C_d^{-1}, including every logarithmic order.
It does not impose coefficientwise positivity on an individual cyclotomic
polynomial, reciprocal, or logarithmic component. Its allowance for negative
individual terms is essential.

### Relation to the registered A086811 target

The registered statement uses M_n=n*primorial(n) and, for a prime q>n>=2,

\[
b(n,q)=M_n\sum_{d\mid M_n}
 \frac{[x^n]\Phi_d(x)+[x^n]\Phi_{dq}(x)}{2d}.
\]

Since q does not divide M_n, for d>1 we have
Phi_dq(x)=Phi_d(x^q)/Phi_d(x). In degrees n<q its numerator contributes only
its constant coefficient. For d=1, Phi_q=(1-x^q)/(1-x), and in degrees n>=2
the polynomials Phi_1=x-1 and C_1=1-x both have zero coefficient. Therefore

\[
b(n,q)=M_n\,s_{M_n}(n).
\]

The theorem above is an auxiliary infinite family of this same complete
divisor average. Every M_n with n>=2 is even, and its number of odd prime
factors grows with n. Thus the odd-modulus theorem does not prove the
unrestricted catalogue statement. The one-factor-of-2 corollary applies to
some small canonical moduli, already inside the previously checked finite
range. The new result is an all-degree, all-prime-power family for use in
further reductions; it does not extend the known finite n-range by itself.

## 2. Prime-power reduction and elementary estimates

If d>1, let D=rad(d) and s=d/D. Möbius inversion gives

\[
C_d(x)=C_D(x^s),\qquad
h_d(n)=
\begin{cases}h_D(n/s),&s\mid n,\\0,&s\nmid n.\end{cases}
\tag{1}
\]

To see the substitution directly, the nonzero Möbius terms in the Euler
product have j=s*k for k dividing D and satisfy mu(d/j)=mu(D/k).

For n>=2 the contribution from d=1 is h_1(n)=1/2. For an odd prime p,

\[
C_p=\frac{1-x^p}{1-x},\qquad C_p^{-1}=\frac{1-x}{1-x^p}.
\]

For every positive k divisible by p, h_p(k)=1/2. For other positive k,
h_p(k)>=-1/2. Fix t=v_p(n). In the sum over d=p^e, only e<=t+1 can contribute.
For e<=t the reduced argument n/p^{e-1} is divisible by p, hence contributes
nonnegatively. At most the single term e=t+1 can be negative, with weight
p^{-(t+1)}<=1/p. Consequently, for every a>=1,

\[
\sum_{e=1}^{a}\frac{h_{p^e}(n)}{p^e}\ge-\frac1{2p}.
\tag{2}
\]

For distinct odd primes p<q, the coefficients of both Phi_pq and the formal
series 1/Phi_pq have absolute value at most 1. Thus h_pq(k)>=-1. With (1) and
the geometric sums of weights, the complete contribution of divisors with
support exactly {p,q} is at least

\[
-\frac1{(p-1)(q-1)}.
\tag{3}
\]

For odd primes p<q<r, the coefficients of Phi_pqr and 1/Phi_pqr have absolute
value at most p-1. Hence h_pqr(k)>=-(p-1), and the complete contribution with
support exactly {p,q,r} is at least

\[
-\frac{p-1}{(p-1)(q-1)(r-1)}
=-\frac1{(q-1)(r-1)}.
\tag{4}
\]

Zero coefficients caused by a failed divisibility condition in (1) satisfy
the same lower bounds. Replacing finite geometric sums by their infinite
limits in (3) and (4) weakens the bounds in the valid direction.

### Primary-source verification of the height bounds

The only external coefficient bounds used in (3) and (4) are as follows.

* Bartlomiej Bzdega, *Bounds on ternary cyclotomic coefficients*, Acta
  Arithmetica 144.1 (2010), Theorem 1.3, DOI 10.4064/aa144-1-2:
  [primary article](https://www.impan.pl/shop/en/publication/transaction/download/product/82419).
  Its hypotheses are p<q,r prime and q!=r. Its two bounds give A+<=p-beta and
  -A-<=beta, where 0<beta<p is an integer. Thus every coefficient has absolute
  value at most p-1. Our use is restricted further to 3<=p<q<r.
* Pieter Moree, *Reciprocal cyclotomic polynomials*, 2007 preprint:
  [primary paper](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2007/114.pdf).
  Lemma 5 gives binary cyclotomic flatness for odd p<q. The explicit binary
  Psi_pq formula and Lemma 4 give binary inverse flatness. Theorem 1 bounds
  the height of Psi_pqr by p-1 for odd p<q<r.

Moree's Psi is the polynomial (x^D-1)/Phi_D, not the infinite formal
reciprocal. Since its degree is D-phi(D)<D,

\[
\Phi_D^{-1}=-\Psi_D\sum_{j\ge0}x^{jD}.
\]

The shifted blocks do not overlap, so the bound for Psi is exactly a bound
for every coefficient of the infinite reciprocal. This also explains why
the prime 2 is not silently inserted into the odd-prime hypotheses. The
factor-of-2 corollary below uses an independent exact identity.

## 3. All triples except three small exceptional supports

For M=p^a q^b r^c with a,b,c>=1 and 3<=p<q<r odd primes, (2)--(4) yield

\[
\begin{aligned}
s_M(n)\ge L(p,q,r):={}&\frac12-\frac1{2p}-\frac1{2q}-\frac1{2r}\\
&-\frac1{(p-1)(q-1)}-\frac1{(p-1)(r-1)}
-\frac2{(q-1)(r-1)}.
\end{aligned}
\tag{5}
\]

This expression is increasing in each of p,q,r for real arguments >1.
If the support is not one of {3,5,7}, {3,5,11}, {3,5,13}, then it belongs to
one of these three ranges:

| Range | Coordinatewise lower anchor | Exact bound at anchor |
|---|---|---|
| p=3, q=5, r>=17 | (3,5,17) | 67/4080 |
| p=3, q>=7, r>=11 | (3,7,11) | 23/462 |
| p>=5, q>=7, r>=11 | (5,7,11) | 141/770 |

Every displayed bound exceeds 1/105. This proves the theorem for all
nonexceptional triples, with no bound on their primes, powers, or degree.

For M with at most two distinct odd primes, the same calculation gives, at
worst,

\[
\frac12-\frac1{2\cdot3}-\frac1{2\cdot5}
-\frac1{(3-1)(5-1)}=\frac{13}{120}>\frac1{105}.
\]

For one odd prime the bound is at least 1/3, and M=1 gives exactly 1/2.
It remains to handle arbitrary powers of the three exceptional supports.

## 4. Finite residue bounds that cover unbounded exponents and degrees

This reduction applies to any fixed finite set P of distinct primes. In its
use here P is one of the three exceptional odd-prime triples. For nonempty
T subset P, put D_T=product_{p in T}p. For U subset T define

\[
c_T(U)=\min\{h_{D_T}(k):k\ge1,\quad
p\nmid k\ (p\in U),\quad p\mid k\ (p\in T\setminus U)\}.
\tag{6}
\]

These minima are computable from a genuinely finite window. The polynomial
C_D has degree phi(D)<D, and its inverse has period D. Thus for k>=D the
polynomial part vanishes, the reciprocal depends only on k modulo D, and
the divisibility conditions in (6) are unchanged under translation by D.
The window 1<=k<=2D contains both the polynomial prefix and a full period
of the tail. Its minimum therefore equals the minimum over all k>=1.

In particular c_T(empty)=1/2: a positive k divisible by D is beyond the
polynomial degree, and the inverse has coefficient 1 at multiples of D.

Let M=product_{p in P}p^{a_p}, allowing a_p=0, and fix n>=2. Write t_p=v_p(n).
For every p define the two nonnegative geometric masses

\[
I_p=\sum_{e=1}^{\min(a_p,t_p)}p^{-e},\qquad
B_p=\begin{cases}p^{-(t_p+1)},&a_p>t_p,\\0,&a_p\le t_p.\end{cases}
\tag{7}
\]

For a divisor of support T, equation (1) kills all choices e_p>t_p+1.
Among the surviving choices, call p a boundary prime if e_p=t_p+1, and an
interior prime if e_p<=t_p. If U is the set of boundary primes, the reduced
argument k=n/product_{p in T}p^{e_p-1} is not divisible by each p in U and is
divisible by each p in T\U. Its coefficient is therefore at least c_T(U).
Sum the positive weights 1/d separately in these ranges. This proves

\[
s_M(n)\ge F_P(I,B):=
\frac12+\sum_{\varnothing\ne T\subseteq P}\sum_{U\subseteq T}
c_T(U)\prod_{p\in U}B_p\prod_{p\in T\setminus U}I_p.
\tag{8}
\]

No independence of coefficient values or residue classes is assumed. Each
individual coefficient has a lower bound valid throughout its class; only
the divisor weights are factored after applying that bound.

### Why only three states per prime are sufficient

If a_p>t_p, put x_p=p^{-t_p}. Then

\[
I_p=\frac{1-x_p}{p-1},\qquad B_p=\frac{x_p}{p}.
\]

If a_p<=t_p, put x_p=p^{-a_p}. Then

\[
I_p=\frac{1-x_p}{p-1},\qquad B_p=0.
\]

In both cases x_p is in [0,1]. After either substitution, (8) is a
multiaffine polynomial in the x_p: each variable has degree at most one.
A multiaffine function on a cube is a convex combination of its vertex
values, so its minimum occurs at a vertex. As the two choices above and
x_p in {0,1} vary, the only states at one prime are

| State | I_p | B_p |
|---|---:|---:|
| 0, absent | 0 | 0 |
| B, boundary | 0 | 1/p |
| I, interior | 1/(p-1) | 0 |

The interior state can be a limiting, unattained geometric mass; enlarging
to that endpoint is valid for a lower bound. The absent state also covers
a_p=0. With three primes there are exactly 3^3=27 vertices. Thus checking
these 27 numbers proves (8) uniformly for every n and every exponent tuple,
not just for a finite sample of exponents or coefficient degrees.

## 5. Exact exceptional certificates

The script `three_prime_positivity.py` constructs each squarefree core C_D
twice: first with Euler factors in truncated formal series, and separately
by exact polynomial division of x^D-1 by all proper cyclotomic factors.
It checks equality of the integer coefficients. It constructs the polynomial
R=(1-x^D)/C_D by exact division and verifies C_D*R=1-x^D, establishing the
inverse period directly. It then computes the minima (6), their witness
degrees, and all vertex values using exact rational arithmetic.

There are 15 distinct squarefree cores, 62 residue-support classes, and
81 vertex values across the three exceptional triples. The largest core is
195, so the largest finite degree window ends at 390. These are certificate
parameters; the proven theorem still has unbounded M and n.

The following table lists all vertex values of F_P. State order follows the
ordered prime triple: (3,5,7), (3,5,11), or (3,5,13).

| State | P=(3,5,7) | P=(3,5,11) | P=(3,5,13) |
|---|---:|---:|---:|
| 000 | 1/2 | 1/2 | 1/2 |
| 00B | 3/7 | 5/11 | 6/13 |
| 00I | 7/12 | 11/20 | 13/24 |
| 0B0 | 2/5 | 2/5 | 2/5 |
| 0BB | 3/10 | 37/110 | 9/26 |
| 0BI | 7/15 | 11/25 | 13/30 |
| 0I0 | 5/8 | 5/8 | 5/8 |
| 0IB | 15/28 | 25/44 | 15/26 |
| 0II | 35/48 | 11/16 | 65/96 |
| B00 | 1/3 | 1/3 | 1/3 |
| B0B | 3/14 | 17/66 | 7/26 |
| B0I | 7/18 | 11/30 | 13/36 |
| BB0 | 1/6 | 1/6 | 1/6 |
| BBB | 1/105 | 1/15 | 16/195 |
| BBI | 7/36 | 14/75 | 13/72 |
| BI0 | 5/12 | 5/12 | 5/12 |
| BIB | 15/56 | 43/132 | 53/156 |
| BII | 35/72 | 11/24 | 65/144 |
| I00 | 3/4 | 3/4 | 3/4 |
| I0B | 9/14 | 15/22 | 9/13 |
| I0I | 7/8 | 33/40 | 13/16 |
| IB0 | 3/5 | 3/5 | 3/5 |
| IBB | 16/35 | 111/220 | 34/65 |
| IBI | 7/10 | 33/50 | 13/20 |
| II0 | 15/16 | 15/16 | 15/16 |
| IIB | 45/56 | 149/176 | 45/52 |
| III | 35/32 | 33/32 | 65/64 |

Every value is positive. The respective minima are 1/105, 1/15, and 16/195.
Together with Sections 2--3, this proves the theorem.

For a small check on the critical BBB vertex at P=(3,5,7), the singleton
minima are all -1/2, the three binary minima are all -1, and the ternary
minimum in the class coprime to 105 is -1. Therefore its value is exactly

\[
\frac12-\frac16-\frac1{10}-\frac1{14}
-\frac1{15}-\frac1{21}-\frac1{35}-\frac1{105}
=\frac1{105}.
\]

The script records a witness for each separate class minimum. Those
individual minima need not be simultaneously attainable; simultaneous
attainability is not needed for a valid lower bound.

## 6. The factor-of-2 corollary and remaining gap

For every odd d, including the special d=1 convention,

\[
C_{2d}(x)=C_d(-x).
\]

Separating divisors of 2M into d and 2d for d dividing odd M gives

\[
S_{2M}(x)=S_M(x)+\frac12S_M(-x),\qquad
s_{2M}(n)=\left(1+\frac{(-1)^n}{2}\right)s_M(n).
\]

The multiplier is 1/2 or 3/2, proving the stated bound 1/210. This identity
cannot simply be iterated with an even M. The arbitrary-2-power case requires
control of the already known dyadic difference or a stronger paired bound.
The method here also supplies no bound for an odd modulus with four or more
distinct prime factors. Neither gap is concealed in the theorem.

## 7. Reproduction and provenance

From this directory:

```sh
python three_prime_positivity.py --output THREE_PRIME_CERTIFICATE.json
```

The command needs only the Python standard library and uses no floating-point
arithmetic, randomized sampling, external package, or network request.
`THREE_PRIME_CERTIFICATE.json` preserves the integer core polynomials,
inverse periods, all 62 class minima with witnesses, all 81 vertex
decompositions, and the three generic-anchor rational inequalities.

The reduction was developed after reading the current registered statement
and these repository sources:

* `statements/oeis-a086811.lean` on main: exact integer/nonnegative target.
* `research/math-fleet/docs/CONTINUATION_20261130.md` on
  `research/math-fleet-control`: general sign remains open; componentwise
  positivity is false.
* w10 at commit `96c1569854090874e2fe296785bb217dbc508f45`,
  `research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md`:
  all-degree positivity for moduli with at most two distinct prime factors.
* w03,
  `research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review/squarefree-geometric-products/THREE_PRIME_POSITIVITY_AND_FOUR_PRIME_OBSTRUCTION.md`:
  positivity of a different auxiliary U_d for three odd squarefree primes.

This result extends the full-average odd-modulus family from two to three
distinct primes and handles all prime-power exponents. It is not a restatement
of the U_d result. Existing fleet branches were not modified.
