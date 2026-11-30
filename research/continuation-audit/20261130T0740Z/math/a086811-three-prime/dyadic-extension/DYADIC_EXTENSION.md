# Arbitrary powers of 2 over three fixed odd prime supports

Status: ordinary mathematical argument with an exact finite certificate.
This is a separate extension of the reviewed odd-modulus theorem. The parent
packet's three author files are hash-bound and unchanged. No Lean or
catalogue acceptance is claimed.

## 1. Exact statement

Use the parent packet's definitions

\[
C_1=1-x,\quad C_d=\Phi_d\ (d>1),\quad
h_d(k)=[x^k](C_d+C_d^{-1})/2,\quad
s_M(n)=\sum_{d\mid M}\frac{h_d(n)}d.
\]

**Theorem.** For every r in {7,11,13}, every four nonnegative integers
a,b,c,d, and every integer n>=2,

\[
\boxed{s_{2^a3^b5^c r^d}(n)\ge\frac1{210}>0.}
\]

The powers and coefficient degree are unbounded. This permits four distinct
prime factors, but only the three displayed prime-support families. It does
not assert the same conclusion for arbitrary choices of three odd primes,
nor for four or more odd primes. In particular it does not settle the
unrestricted registered A086811 statement. Its special canonical moduli are
already inside the known finite coefficient range.

The proof preserves the full signed coefficient sum. A negative intermediate
lower-envelope vertex appears and is repaired by retaining a coefficient
correlation; it is not suppressed or interpreted as a counterexample.

## 2. The exact dyadic coefficient identity

Let N be odd, n=2^t m with m odd, and a>=0. For odd d,
C_{2d}(x)=C_d(-x), including d=1. For e>=1,

\[
C_{2^e d}(x)=C_{2d}(x^{2^{e-1}}).
\]

Consequently the contribution at level e vanishes unless e<=t+1, and

\[
s_{2^aN}(n)=s_N(n)+
\sum_{e=1}^{\min(a,t+1)}\frac{(-1)^{n/2^{e-1}}}{2^e}
s_N(n/2^{e-1}).
\tag{1}
\]

If a=0 the reviewed odd theorem applies. If 1<=a<=t, every term on the
right of (1) has positive sign and degree at least 2, so the odd lower bound
1/105 already suffices. If t=0 and a>=1, the expression is s_N(n)/2, hence
at least 1/210.

The only case requiring new work is a>=t+1 with t>=1. In that case (1) is
independent of how much larger a is, and becomes

\[
s_{2^aN}(2^t m)=\frac32s_N(2^t m)
 +\sum_{\ell=1}^{t-1}2^{-(t-\ell+1)}s_N(2^\ell m)
 -2^{-(t+1)}s_N(m).
\tag{2}
\]

All unit-constant formal series have opposite first coefficients to their
reciprocals, so s_N(1)=0. This covers the m=1 boundary without applying a
degree>=2 lower bound at degree 1.

## 3. An upper bound and the infinite dyadic tail

The reviewed parent theorem gives s_N(k)>=1/105 for odd N with at most three
distinct prime factors and k>=2. A uniform upper bound for these same N is

\[
s_N(k)\le\frac54\qquad(k\ge1).
\tag{3}
\]

Here is a derivation. For k>=1, h_p(k)<=1/2. The pure p-power group therefore
has upper bound 1/(2(p-1)). The binary and ternary absolute height bounds
verified in the parent packet give upper bounds 1/((p-1)(q-1)) for a binary
support and 1/((q-1)(r-1)) for a ternary support p<q<r. Together with the
d=1 term, which is at most 1/2, the resulting upper bound is

\[
U(p,q,r)=\frac12+\sum_{v\in\{p,q,r\}}\frac1{2(v-1)}
 +\frac1{(p-1)(q-1)}+\frac1{(p-1)(r-1)}
 +\frac2{(q-1)(r-1)}.
\]

It decreases coordinatewise, and U(3,5,7)=5/4. For fewer prime factors one
omits positive summands and obtains the same uniform upper bound. Degree 1
also satisfies it because s_N(1)=0.

The positive weights in (2) sum to 2-2^{-t}. Therefore for t>=6,

\[
\begin{aligned}
s_{2^aN}(2^t m)
&\ge\frac{2-2^{-t}}{105}-\frac54\,2^{-(t+1)}\\
&\ge\frac{491}{53760}>\frac1{210}.
\end{aligned}
\tag{4}
\]

The displayed expression increases with t; its minimum on t>=6 occurs at
t=6. The negative term in (2) uses the upper bound, so the possibility m=1
does not cause a problem. The tail argument is valid for arbitrary odd N
with at most three odd primes. Only t=1,2,3,4,5 remain for the fixed support
families in this packet.

## 4. A finite envelope for the five remaining valuations

For t>=1, squarefree odd D>1, and positive odd k, define

\[
K_{t,D}(k)=\frac32h_D(2^t k)
 +\sum_{\ell=1}^{t-1}2^{-(t-\ell+1)}h_D(2^\ell k)
 -2^{-(t+1)}h_D(k).
\tag{5}
\]

For D=1 the same expression is bounded below, for all positive odd k, by

\[
\beta_t=1-\frac3{2^{t+2}}.
\tag{6}
\]

Indeed h_1(j)=1/2 for j>=2. At k>1 every term in (5) is evaluated at such
a degree; at k=1 its last, negative term vanishes, making the expression
larger than (6).

Fix P=(3,5,r) with r in {7,11,13}. For nonempty T subset P, D_T=product T,
and U subset T, let

\[
c_{t,T}(U)=\min\{K_{t,D_T}(k):k\ge1\text{ odd},\quad
p\nmid k\ (p\in U),\quad p\mid k\ (p\in T\setminus U)\}.
\tag{7}
\]

These minima have a finite exact window 1<=k<=3D_T, restricted to odd k.
For k>=D_T, all polynomial parts in (5) vanish; each reciprocal term is
periodic in k with period D_T. A translation by 2D_T preserves both this
period and oddness. The interval D_T<=k<3D_T therefore contains a full tail
period within the odd integers. The remaining initial values are included
as well. Divisibility by primes in T is preserved by the same translation.

Write N=product_{p in P}p^{a_p}, allowing a_p=0, and let u_p=v_p(m). Define
the masses I_p,B_p exactly as in the parent packet:

\[
I_p=\sum_{e=1}^{\min(a_p,u_p)}p^{-e},\qquad
B_p=\begin{cases}p^{-(u_p+1)},&a_p>u_p,\\0,&a_p\le u_p.\end{cases}
\]

For a divisor with odd support T and scale s=d/D_T, the condition s|m is
equivalent to s|2^ell*m for every ell in (5). Thus either all its kernel
terms vanish, or substitution reduces all of them to K_{t,D_T}(m/s).
The boundary/interior classification of the odd prime exponents therefore
works for the entire kernel, not merely term by term. It yields

\[
s_{2^aN}(2^t m)\ge
F_{P,t}(I,B):=\beta_t+
\sum_{\varnothing\ne T\subseteq P}\sum_{U\subseteq T}
c_{t,T}(U)\prod_{p\in U}B_p\prod_{p\in T\setminus U}I_p.
\tag{8}
\]

Each pair (I_p,B_p) lies on the absent/interior or boundary/interior segment
from the parent argument. Hence (8) is bounded by its 27 vertices with
states 0=(0,0), B=(0,1/p), and I=(1/(p-1),0). This is the same all-exponent
reduction as before, now applied to a genuinely paired dyadic coefficient.

The exact minimum of the 27 raw vertex bounds in each case is:

| t | P=(3,5,7) | P=(3,5,11) | P=(3,5,13) |
|---|---:|---:|---:|
| 1 | -11/420, repaired below | 23/660 | 7/390 |
| 2 | 29/140 | 169/660 | 881/3120 |
| 3 | 143/672 | 71/220 | 133/390 |
| 4 | 53/168 | 4007/10560 | 967/2496 |
| 5 | 1439/4480 | 8131/21120 | 207/520 |

All entries except the explicitly marked one exceed 1/210. The negative
entry is an insufficient lower bound, not a negative value of s_M(n).

## 5. Resolving the single negative envelope vertex

For P=(3,5,7), t=1, exactly one of the 27 raw vertices is nonpositive:
BBB=-11/420. Every other vertex is at least 3/20. There are two ways the
coefficient configuration can avoid that loose bound.

### 5.1 An absent boundary or a positive odd-prime valuation

If any a_p<=u_p, its B_p is zero. Its mass pair uses only the 0/I segment,
so the bad BBB vertex is unavailable and the bound is at least 3/20.

Otherwise all three boundary masses are present. Their interpolation
parameters are x_p=p^{-u_p}. If any u_p>=1, then x_p<=1/p, a smaller interval
than the unrestricted [0,1] used above. At the upper endpoint x_p=1/p, the
only potentially bad vertex becomes the mixture

\[
\frac1p F(BBB)+\left(1-\frac1p\right)
F(\text{BBB with the p-state replaced by I}).
\]

The exact numbers are:

| Restricted p | Corresponding interior vertex | New endpoint value |
|---|---:|---:|
| 3 | IBB=267/560 | 779/2520 |
| 5 | BIB=65/224 | 953/4200 |
| 7 | BBI=67/360 | 229/1470 |

Each new endpoint is greater than 3/20. Every other new vertex is a convex
combination of old vertices already at least 3/20. Thus the restricted
multiaffine envelope is at least 3/20 whenever any u_p>0.

### 5.2 All three odd valuations vanish: retain the correlation

The remaining case has u_3=u_5=u_7=0, all three primes present in N, and
m coprime to 105. Every divisor containing a higher odd prime power has
zero coefficient at both m and 2m. The full expression (2) therefore reduces
exactly to

\[
\frac32s_{105}(2m)-\frac14s_{105}(m),\qquad
m\ge1\text{ odd},\quad \gcd(m,105)=1.
\tag{9}
\]

This calculation keeps all divisors evaluated at the same m. It does not
replace their coefficients by independently chosen minima. For m>=105 its
polynomial parts vanish and it is periodic under m->m+210, which also
preserves oddness and the coprimality restriction. Thus a finite window
1<=m<=315 covers all m in (9). There are 72 admissible values in that window.
Their exact minimum is

\[
\boxed{\frac{13}{60}},\qquad\text{attained at }m=53.
\]

The m=1 value is calculated with s_105(1)=0, not with a degree>=2 formula
for the d=1 term. Combining the two subcases repairs the formerly negative
row to a valid uniform lower bound 3/20>1/210.

## 6. Completion, reproducibility, and limits

The cases a=0, a<=t, and t=0 were resolved by (1) and the reviewed odd
theorem. The infinite tail t>=6 was resolved by (4). The remaining fifteen
support/valuation cases are covered by Sections 4--5. This exhausts all
nonnegative exponents and all n>=2, proving the stated theorem.

Run from this directory:

```sh
python dyadic_extension.py --output DYADIC_CERTIFICATE.json
```

The script uses only standard-library integer and rational arithmetic. It
checks the SHA256 hashes of the three frozen parent author files before
importing their independently reviewed core-construction routine. The
certificate preserves all 390 class minima (including repeated cores at
different t), their witness degrees, the 405 raw vertex decompositions,
the three restricted endpoint values, all 72 values in the correlated
critical check, and the exact dyadic-tail inequality.

The general height bounds and their primary-source hypotheses are exactly
those verified in `../THREE_PRIME_POSITIVITY.md`; no additional external
mathematical theorem is used here. The extension's main new feature is the
coupling in (9), together with the restricted interpolation parameter when
an odd valuation is positive.

For an arbitrary set of three odd primes, this work already controls odd
coefficient degrees, the tail v2(n)>=6, and any 2-exponent a<=v2(n).
The five remaining small positive 2-valuations with a>v2(n) still need a
uniform argument beyond the three fixed supports treated here. Moduli with
four or more odd primes remain outside both packets. No unchanged catalogue
checker has run on this ordinary proof, and the registered general sign
problem remains open.
