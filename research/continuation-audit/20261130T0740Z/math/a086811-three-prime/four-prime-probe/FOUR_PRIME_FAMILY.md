# A full-average positive family with four odd prime divisors

Status: ordinary mathematical argument with an exact finite certificate.
This packet is separate from, and does not modify, the frozen three-odd-prime
results. It does not claim a Lean theorem or catalogue acceptance.

## 1. Exact theorem and scope

Use the same formal power-series normalization throughout:

\[
C_1(x)=1-x,\qquad C_d(x)=\Phi_d(x)\ (d>1),\qquad
h_d(k)=[x^k]\frac{C_d+C_d^{-1}}2,\qquad
s_M(n)=\sum_{d\mid M}\frac{h_d(n)}d.
\]

**Theorem.** For every prime r>7, every a,b,c,d>=0, and every n>=2,

\[
\boxed{s_{3^a5^b7^c r^d}(n)\ge\frac{29}{163520}>0.}
\]

Thus the fourth odd prime, all four exponents, and the coefficient degree
are unbounded. Zero exponents are included. The first three possible odd
prime factors are specifically 3,5,7; this is not a theorem about arbitrary
sets of four odd primes.

**Corollary with one factor of 2.** For the same odd M=3^a5^b7^c r^d,

\[
\boxed{s_{2M}(n)\ge\frac{29}{327040}>0\qquad(n\ge2).}
\]

No arbitrary additional powers of 2 are included in this corollary. The
general A086811 sign target remains open.

## 2. Every sufficiently large fourth prime is covered analytically

Put N_0=3^a5^b7^c. The frozen odd-modulus theorem gives

\[
s_{N_0}(n)\ge\frac1{105}\qquad(n\ge2).
\tag{1}
\]

We bound the absolute contribution of every divisor newly introduced by
the r-power. The existing binary and ternary cyclotomic and inverse-series
height bounds give the following bounds for positive-degree h coefficients:

| Squarefree support | Absolute h bound |
|---|---:|
| r | 1/2 |
| 3r,5r,7r | 1 each |
| 3*5*r | 2 |
| 3*7*r | 2 |
| 5*7*r | 4 |
| 3*5*7*r | 35, proved below |

The odd-prime hypotheses hold because r>7. For a divisor with higher powers,
C_d(x)=C_rad(d)(x^{d/rad(d)}), so its coefficient is either zero or a
coefficient with that squarefree support. Thus the same bounds apply to
arbitrary prime powers.

### The quaternary bound 35

The exact, already verified core data for C_105 give

\[
\sum_j|[x^j]C_{105}(x)|=35,\qquad
|[x^k]C_{105}(x)^{-1}|\le1\quad(k\ge0).
\tag{2}
\]

The second statement is an all-degree bound because the reciprocal has
period 105; the parent certificate stores a complete period. The script
rechecks both numerical assertions from the frozen core construction.

For r prime with r not dividing D, the Euler product directly gives

\[
C_{Dr}(x)=\frac{C_D(x^r)}{C_D(x)}.
\tag{3}
\]

Apply this at D=105. A coefficient of C_105(x^r)/C_105(x) is a sum of
coefficients of the finite numerator times reciprocal coefficients bounded
by 1. Its absolute value is therefore at most the norm 35 in (2). The
same argument applies to the reciprocal C_105(x)/C_105(x^r): its numerator
is again the finite C_105, and its denominator inverse has coefficients
of absolute value at most 1 or zero. Both series have coefficient height
at most 35, so their average h_105r does too. This proof needs no general
quaternary height theorem.

### Sum the weights of all new divisors

The total geometric mass for positive powers of a prime p is 1/(p-1).
Consequently, for N=N_0*r^d and every n>=2,

\[
\begin{aligned}
|s_N(n)-s_{N_0}(n)|
&\le\frac1{r-1}\left[
\frac12+
\left(\frac12+\frac14+\frac16\right)+
\left(\frac2{2\cdot4}+\frac2{2\cdot6}+\frac4{4\cdot6}\right)+
\frac{35}{2\cdot4\cdot6}\right]\\
&=\frac{131}{48(r-1)}.
\end{aligned}
\tag{4}
\]

Finite exponent ranges only reduce the positive mass used for this absolute
bound. If an exponent is zero, the corresponding omitted group still
satisfies the bound.

For every r>=293, equations (1) and (4) give

\[
s_N(n)\ge\frac1{105}-\frac{131}{48(r-1)}
\ge\frac1{105}-\frac{131}{48\cdot292}
=\frac{29}{163520}>0.
\tag{5}
\]

Only primes 11<=r<293 remain. There are exactly 57, and the largest is 283.
The script obtains this list by exact trial-division primality checks; it
does not assume that no prime lies between 283 and 293.

## 3. A finite coefficient envelope for every exponent tuple

Fix one remaining prime r and P={3,5,7,r}. For nonempty T subset P, let
D_T=product_{p in T}p. For U subset T define

\[
c_T(U)=\min\{h_{D_T}(k):k\ge1,\ p\nmid k\ (p\in U),
\ p\mid k\ (p\in T\setminus U)\}.
\tag{6}
\]

These are genuinely finite minima. C_D has degree phi(D)<D and its inverse
has period D. Once k>=D, the polynomial part vanishes, and translation by
D preserves both the reciprocal coefficient and the divisibility class.
The window 1<=k<=2D therefore contains the polynomial prefix and a full
periodic tail for every class.

Write N=product_{p in P}p^{a_p}, and fix n>=2. Put t_p=v_p(n). A divisor
of support T and exponents e_p contributes only when e_p<=t_p+1 for all p.
The exponents e_p<=t_p have total weight

\[
I_p=\sum_{e=1}^{\min(a_p,t_p)}p^{-e},
\]

while the possible boundary exponent e_p=t_p+1 has weight

\[
B_p=\begin{cases}p^{-(t_p+1)},&a_p>t_p,\\0,&a_p\le t_p.\end{cases}
\]

The reduced argument n/product p^{e_p-1} is not divisible by a boundary
prime and is divisible by an interior prime. Apply the corresponding
minimum (6), and only then sum the positive weights. This proves

\[
s_N(n)\ge F_P(I,B):=\frac12+
\sum_{\varnothing\ne T\subseteq P}\sum_{U\subseteq T}
c_T(U)\prod_{p\in U}B_p\prod_{p\in T\setminus U}I_p.
\tag{7}
\]

The d=1 coefficient is exactly 1/2 because n>=2. This step does not
assume independently attainable coefficient minima.

If a_p>t_p, set x_p=p^{-t_p}; then
I_p=(1-x_p)/(p-1), B_p=x_p/p. If a_p<=t_p, set x_p=p^{-a_p}; then the same
I_p formula holds and B_p=0. Thus each mass pair lies on the segment
joining the interior point (1/(p-1),0) either to (0,1/p) or to (0,0).
Expression (7) is affine in each mass pair. Its extremal lower bounds are
therefore the 3^4=81 product vertices, with states I, B, and 0 respectively.

This argument covers valuation 0, finite exponent truncation, and
unbounded powers. A limiting interior mass is a valid enlarged endpoint,
even when it is not attained by a finite exponent.

## 4. Retaining the missing correlation at the all-boundary vertex

For each of the 57 primes, every vertex other than BBBB is positive.
Across all those vertices and all 57 primes, the exact minimum is 5/528.
The BBBB value may be negative; for example it is -26/231 when r=11.
It is a loose lower bound, not a negative complete divisor average.

The following exhaustive split repairs that one vertex for every finite r.

**A boundary is absent.** If any a_p<=t_p, its coordinate uses the 0/I
segment, so BBBB is inaccessible. The lower bound is at least the minimum
of the other vertices.

**Every boundary is present and an odd-prime valuation is positive.** If
some t_p>=1, then x_p<=1/p. Restrict that coordinate to [0,1/p]. The only
new vertex not already a convex combination of non-BBBB vertices has value

\[
\frac1pF_P(BBBB)+\left(1-\frac1p\right)
F_P(\text{BBBB with its p-state replaced by I}).
\tag{8}
\]

The certificate checks these four quantities for each of the 57 primes.
Their exact aggregate minimum is 59/25410, attained at r=p=11. Every
other restricted vertex is a convex combination of old non-BBBB vertices.

**Every boundary is present and all four valuations vanish.** Now n is
coprime to R=105r. Each higher-power divisor has zero coefficient, so the
entire expression equals s_R(n). All divisor terms still use the same n.
For n>=R every polynomial part vanishes and the full expression is
periodic with period R. Hence all n>=2 with gcd(n,R)=1 are covered by
the finite window 2<=n<=2R. The coefficient at n=1 is deliberately
excluded; it is outside the theorem.

The exact aggregate minimum over these correlated checks, for all 57 r,
is 16/77, attained at r=11,n=1156. These checks do not replace the different
divisor coefficients by independently chosen minima.

The three aggregate bounds are:

| Finite-case mechanism | Exact minimum over all applicable cases |
|---|---:|
| A non-BBBB vertex | 5/528 |
| A restricted endpoint from a positive valuation | 59/25410 |
| The correlated coprime full average | 16/77 |

Every finite case therefore has lower bound at least 59/25410, which is
larger than 29/163520. Together with (5), this proves the theorem.

For a concrete check at the hardest small support P={3,5,7,11}, the four
restricted values (8), in prime order, are

\[
\frac{1297}{6930},\quad\frac{113}{1155},\quad
\frac{79}{1617},\quad\frac{59}{25410}.
\]

The finite certificate retains the individual values and witness degrees
for every other support as well.

## 5. Exact construction and reproducible evidence

The three frozen parent author files are checked against their SHA256 hashes
before any computation. Their small squarefree core data supply C_D and an
inverse period for D dividing 105. All new cores involving r are computed
by two methods:

1. Multiply and divide the sparse Euler factors in truncated integer power
   series through degree 2Dr.
2. Use C_Dr=C_D(x^r)/C_D(x) and its reciprocal. For the first quotient,
   reciprocal coefficients have period D, so each interval of r consecutive
   degrees is obtained from a finite partial sum of shifted period blocks.
   For the reciprocal quotient, multiply the finite C_D by the inverse
   period placed at multiples of r.

The two complete integer arrays agree. The script also checks the known
cyclotomic degree, vanishing above that degree, and the complete inverse
period. This second construction avoids an impractically large dense
polynomial division while retaining exact arithmetic.

The completed finite calculation contains:

| Check | Count |
|---|---:|
| Finite fourth primes | 57 |
| Distinct squarefree cores | 463 |
| New integer coefficient comparisons between the two constructions | 6,118,032 |
| Divisibility-class minima, with repeated cores counted | 4,560 |
| Product vertices | 4,617 |
| Correlated coprime coefficients | 759,111 |
| Largest squarefree core | 29,715 |
| Largest finite coefficient window endpoint | 59,430 |

All arithmetic uses integers and exact rational numbers. The finite windows
serve the prefix/period proof; they are not restrictions on the theorem's n.

Run from this directory:

```sh
python probe_four_prime.py --output FOUR_PRIME_CERTIFICATE.json
```

The historical `probe_` filename is retained for continuity. The final
certificate records the exact theorem and its scope, the frozen dependency
hashes, all class minima and witnesses, all 81 vertices per prime, every
restricted endpoint, each correlated minimum and witness, and hashes of
the core coefficient/period arrays. It reproduces the three aggregate
bounds and the large-prime bound. Use `--progress` only to request a line
for each prime during execution.

## 6. One factor of 2 and the remaining limits

For odd M, the exact identity C_2d(x)=C_d(-x) gives

\[
s_{2M}(n)=\left(1+\frac{(-1)^n}{2}\right)s_M(n).
\]

The multiplier is 1/2 or 3/2, proving the stated corollary. The identity
does not iterate with an even M, so further powers of 2 require a new
argument. The present proof also does not vary the first three odd primes
away from 3,5,7.

The binary and ternary height results used in Section 2 are exactly the
primary results verified in `../THREE_PRIME_POSITIVITY.md`:
[Bzdega, Theorem 1.3](https://www.impan.pl/shop/en/publication/transaction/download/product/82419)
and [Moree, Lemmas 4--5 and Theorem 1](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2007/114.pdf).
The new quaternary estimate is the direct finite-numerator argument above.

For the canonical modulus M_n=n*primorial(n), the odd prime support first
becomes {3,5,7,11} at n=11 and then includes five odd primes from n=13.
The one-factor-of-2 corollary includes the canonical n=11 case; n=12 has
additional powers of 2 and is not obtained from this corollary. Both lie
within the earlier finite computations anyway. This packet proves a new
infinite auxiliary family, while the growing-prime-cutoff sign problem
remains open.
