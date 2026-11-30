# Complete divisor-average positivity with at most three odd primes

Status: ordinary mathematical proof with an exact finite certificate. This
extends the separately frozen odd-modulus and fixed-support dyadic packets.
All author-file dependencies are hash-bound. No Lean theorem or catalogue
acceptance is claimed.

## 1. Theorem and exact normalization

In Q[[x]], define

\[
C_1(x)=1-x,\qquad C_d(x)=\Phi_d(x)\ (d>1),\qquad
h_d(k)=[x^k]\frac{C_d+C_d^{-1}}2,
\]

and for every positive integer M define

\[
S_M(x)=\sum_{d\mid M}\frac{C_d+C_d^{-1}}{2d},\qquad
s_M(n)=[x^n]S_M(x)=\sum_{d\mid M}\frac{h_d(n)}d.
\]

**Theorem.** For every positive integer M with at most three distinct odd
prime divisors, and every integer n>=2,

\[
\boxed{s_M(n)\ge\frac1{153720}>0.}
\]

The odd primes are arbitrary, all their exponents are arbitrary, and the
power of 2 in M is arbitrary. The bound is uniform and is not claimed sharp.
This is the complete divisor average, not an individual logarithmic order
or a sum with some negative contributions deleted.

Equivalently, it suffices to prove the bound for

\[
M=2^a p^b q^c r^d,
\quad3\le p<q<r\text{ odd primes},\quad a,b,c,d\ge0.
\]

Zero exponents are deliberately allowed. Any set of at most three odd
prime divisors can be completed to such a triple, using unused primes from
{3,5,7} if necessary.

This theorem remains an auxiliary family for A086811. For the registered
M_n=n*primorial(n), a prime Q>n>=2 gives b(n,Q)=M_n*s_{M_n}(n), as proved in
the parent packet. But M_n has more than three odd prime divisors once
n>=11. Thus the new theorem does not settle the unrestricted catalogue
sign conjecture, and it does not by itself extend the previously checked
finite range n=2,...,34.

## 2. Established bounds and their hypotheses

The frozen parent packet proves for every odd N with at most three distinct
prime divisors

\[
\frac1{105}\le s_N(k)\le\frac54\quad(k\ge2),\qquad s_N(1)=0.
\tag{1}
\]

Its lower bound includes arbitrary prime powers. The upper bound follows
by summing absolute coefficient bounds, as detailed in the frozen dyadic
extension. For N=p^b q^c r^d with b,c,d>=0, the more precise bounds used here
are

\[
\begin{aligned}
L(p,q,r)={}&\frac12-\frac1{2p}-\frac1{2q}-\frac1{2r}
-\frac1{(p-1)(q-1)}-\frac1{(p-1)(r-1)}
-\frac2{(q-1)(r-1)},\\
U(p,q,r)={}&\frac12+\frac1{2(p-1)}+\frac1{2(q-1)}+\frac1{2(r-1)}
+\frac1{(p-1)(q-1)}+\frac1{(p-1)(r-1)}
+\frac2{(q-1)(r-1)}.
\end{aligned}
\tag{2}
\]

They satisfy L<=s_N(k)<=U for k>=2, and the upper bound also holds at k=1.
They remain valid when an exponent is zero, since the corresponding
negative lower-bound terms or positive upper-bound terms only weaken the
inequality.

For clarity, the coefficient facts behind (2) are: h_p(k) is in
[-1/2,1/2] for positive k; binary h_pq has absolute value at most 1; ternary
h_pqr has absolute value at most p-1. The pure p-power contribution has
the improved lower bound -1/(2p), because all terms except possibly the
single boundary exponent are nonnegative. Geometric weight sums handle
binary and ternary prime-power groups.

The primary-source hypotheses were checked in the parent packet:

* [Bzdega, Acta Arithmetica 144.1 (2010), Theorem 1.3](https://www.impan.pl/shop/en/publication/transaction/download/product/82419)
  supplies the ternary Phi bound for distinct primes p<q,r; our use is
  restricted to odd 3<=p<q<r.
* [Moree, Reciprocal cyclotomic polynomials(2007)](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2007/114.pdf),
  Lemmas 4--5 and Theorem 1, supplies binary and ternary inverse bounds for
  odd primes. Its Psi_D=(x^D-1)/Phi_D has degree below D, and
  1/Phi_D=-Psi_D*sum_{j>=0}x^{jD}, so the bound applies to the entire inverse
  series. No prime 2 case is inferred from an odd-prime hypothesis.

No further external mathematical result is introduced in this extension.

## 3. All powers of 2: reduction to a positive dyadic valuation

Write n=2^t m with m odd. Since C_{2d}(x)=C_d(-x) for odd d and
C_{2^e d}(x)=C_{2d}(x^{2^{e-1}}), one has

\[
s_{2^aN}(n)=s_N(n)+
\sum_{e=1}^{\min(a,t+1)}2^{-e}(-1)^{n/2^{e-1}}
s_N(n/2^{e-1}).
\tag{3}
\]

If a=0, use (1). If 1<=a<=t, every additional term has positive sign and
degree at least 2, so the same lower bound suffices. If t=0 and a>=1,
the value is s_N(n)/2>=1/210.

It remains to handle a>=t+1 with t>=1. Define

\[
\mathcal D_t f(m)=\frac32 f(2^t m)
 +\sum_{\ell=1}^{t-1}2^{-(t-\ell+1)}f(2^\ell m)
 -2^{-(t+1)}f(m).
\tag{4}
\]

Then s_{2^aN}(2^t m)=D_t(s_N)(m). The positive weights in (4) sum to
2-2^{-t}; the sum of the absolute values of all its weights is
2-2^{-(t+1)}<2.

From (1), whenever t>=6,

\[
\mathcal D_t(s_N)(m)
\ge\frac{2-2^{-t}}{105}-\frac54\,2^{-(t+1)}
\ge\frac{491}{53760}>\frac1{153720}.
\tag{5}
\]

At m=1 only an upper bound is applied to s_N(m), so s_N(1)=0 is fully
compatible with this argument. The remaining small valuations are t=1,...,5.

## 4. Generic bounds leave only three strips of prime triples

Using (2) in (4) yields, for all t>=1,

\[
\mathcal D_t(s_N)(m)
\ge(2-2^{-t})L-2^{-(t+1)}U.
\tag{6}
\]

Where L>0, this expression increases with t. Its value at t=1 is

\[
B(p,q,r):=\frac32L(p,q,r)-\frac14U(p,q,r).
\tag{7}
\]

L increases coordinatewise for p,q,r>1 and U decreases coordinatewise.
Therefore B increases coordinatewise. At each of the following anchors,
L is positive and the exact B value is at least 1/153720:

| Anchor | L | U | B |
|---|---:|---:|---:|
| (5,7,11) | 141/770 | 103/120 | 2221/36960 |
| (3,7,61) | 4811/30744 | 169/180 | 1/153720 |
| (3,11,17) | 2957/17952 | 37/40 | 947/59840 |

This proves the desired bound in the ranges p>=5, or p=3,q=7,r>=61, or
p=3,q>=11,r>=17. The remaining triples are:

1. (3,5,r), for arbitrary prime r>5;
2. (3,7,r), with 11<=r<61;
3. (3,11,13).

The first family is reduced further by a direct estimate on the extra prime.

## 5. Adding a large prime to the {3,5} family

For N_0=3^b5^c, all b,c>=0, odd m>=1, and every t>=1, the fixed-support
dyadic certificate implies

\[
\mathcal D_t(s_{N_0})(m)\ge\frac3{20}.
\tag{8}
\]

For t=1,...,5, this uses the nine vertices in which the third odd prime
is absent. Their exact minima are respectively

\[
\frac3{20},\quad\frac{23}{60},\quad\frac{209}{480},
\quad\frac{59}{120},\quad\frac{95}{192}.
\]

For t>=6, the two-prime estimates 13/120<=s_{N_0}(k)<=1 for k>=2 give

\[
\mathcal D_t(s_{N_0})(m)
\ge(2-2^{-t})\frac{13}{120}-2^{-(t+1)}
\ge\frac{1591}{7680}>\frac3{20}.
\]

As before, s_{N_0}(1)=0 handles the possible degree 1 in the negative term.

Let r>5 be an odd prime and N=N_0*r^d. For every positive k, the divisors
present in s_N(k)-s_{N_0}(k) have support {r}, {3,r}, {5,r}, or {3,5,r}.
The corresponding absolute h bounds are 1/2,1,1,2. Summing their geometric
weights gives

\[
\begin{aligned}
|s_N(k)-s_{N_0}(k)|
&\le\frac1{r-1}
\left(\frac12+\frac1{3-1}+\frac1{5-1}
 +\frac2{(3-1)(5-1)}\right)\\
&=\frac3{2(r-1)}.
\end{aligned}
\tag{9}
\]

The estimate also holds when any exponent, including d, is zero. The
absolute-weight sum of (4) is below 2, so (8)--(9) imply

\[
\mathcal D_t(s_N)(m)\ge\frac3{20}-\frac3{r-1}.
\tag{10}
\]

For r>=23 this is at least 3/220>1/153720. Thus only the five supports
(3,5,r) with r=7,11,13,17,19 need a finite certificate.

## 6. The exact finite remainder and all-exponent coverage

The remaining support list has exactly 19 triples:

* (3,5,r), r in {7,11,13,17,19};
* (3,7,r), r in {11,13,17,19,23,29,31,37,41,43,47,53,59};
* (3,11,13).

For each support and t=1,...,5, use the same finite kernel envelope already
proved in `../dyadic-extension/DYADIC_EXTENSION.md`. Its ingredients are
summarized here to make the uniform quantifiers explicit.

For a nonempty subset T of a fixed prime support, D=product T, and U subset
T, compute the minimum of D_t(h_D)(k) over positive odd k that are divisible
by the primes in T\U and not divisible by those in U. The polynomial parts
vanish when k>=D, and the reciprocal parts are periodic with period D.
Restricting k to odd values gives a complete finite window 1<=k<=3D.

For each prime p of exponent a_p in N and valuation u_p in m, all surviving
divisors have exponent at most u_p+1. The interior exponents have total
weight I_p=sum_{e=1}^{min(a_p,u_p)}p^{-e}, and the boundary has weight
B_p=p^{-(u_p+1)} if a_p>u_p and zero otherwise. Applying the class minimum
before summing the positive divisor weights gives a lower bound

\[
1-\frac3{2^{t+2}}+
\sum_{\varnothing\ne T}\sum_{U\subseteq T}
c_{t,T}(U)\prod_{p\in U}B_p\prod_{p\in T\setminus U}I_p.
\tag{11}
\]

For each p, (I_p,B_p) lies on one of the two segments joining
(0,0), (0,1/p), and (1/(p-1),0). Expression (11) is affine in each pair,
so its minimum is bounded by the 27 products of those three vertices.
The valuation 0 endpoint, finite exponent truncation, and unbounded
exponents are all included by these segments. No independence of residue
values is presumed; the class minima are valid for every member of a class.

The resulting vertex minima are:

| Odd support | t=1 | t=2 | t=3 | t=4 | t=5 |
|---|---:|---:|---:|---:|---:|
| (3,5,7) | 3/20 after repair | 29/140 | 143/672 | 53/168 | 1439/4480 |
| (3,5,11) | 23/660 | 169/660 | 71/220 | 4007/10560 | 8131/21120 |
| (3,5,13) | 7/390 | 881/3120 | 133/390 | 967/2496 | 207/520 |
| (3,5,17) | 61/1020 | 26/85 | 1477/4080 | 2283/5440 | 2767/6528 |
| (3,5,19) | 47/570 | 229/760 | 106/285 | 7799/18240 | 163/380 |
| (3,7,11) | 233/1848 | 599/1848 | 2573/7392 | 1075/2464 | 13397/29568 |
| (3,7,13) | 127/1092 | 115/336 | 267/728 | 611/1344 | 341/728 |
| (3,7,17) | 421/2856 | 130/357 | 4409/11424 | 775/1632 | 22385/45696 |
| (3,7,19) | 265/1596 | 565/1596 | 841/2128 | 587/1216 | 8409/17024 |
| (3,7,23) | 697/3864 | 427/1104 | 2069/5152 | 1271/2576 | 7835/15456 |
| (3,7,29) | 16/87 | 275/696 | 193/464 | 6555/12992 | 5041/9744 |
| (3,7,31) | 253/1302 | 587/1488 | 727/1736 | 1759/3472 | 10553/20832 |
| (3,7,37) | 1171/6216 | 1675/4144 | 3523/8288 | 3187/6216 | 17457/33152 |
| (3,7,41) | 1385/6888 | 401/984 | 3939/9184 | 677/1312 | 29177/55104 |
| (3,7,43) | 495/2408 | 5795/14448 | 1033/2408 | 29803/57792 | 639/1204 |
| (3,7,47) | 77/376 | 931/2256 | 569/1316 | 10901/21056 | 16831/31584 |
| (3,7,53) | 1835/8904 | 1233/2968 | 323/742 | 443/848 | 1193/2226 |
| (3,7,59) | 263/1239 | 4121/9912 | 2887/6608 | 41591/79296 | 42547/79296 |
| (3,11,13) | 571/3432 | 2771/6864 | 241/528 | 4647/9152 | 28745/54912 |

There is exactly one nonpositive raw vertex in all 95 cases: BBB=-11/420
for (3,5,7),t=1. Its rigorous repair is unchanged from the frozen fixed
support proof. If any boundary is absent, all accessible vertices are
positive. If any odd valuation is positive, its interpolation parameter
is at most 1/p, and the three newly restricted endpoint values are
779/2520, 953/4200, 229/1470, all above 3/20. If all three odd valuations vanish,
the entire coefficient reduces to

\[
\frac32s_{105}(2m)-\frac14s_{105}(m),\quad
m\text{ odd},\quad\gcd(m,105)=1.
\]

The correlated finite check over 1<=m<=315 has minimum 13/60 at m=53.
It retains the same m across all divisors and therefore repairs the loose
independent-minimum estimate. The corrected uniform bound for this case
is 3/20. The certificate recomputes that correlated check and reproduces
the frozen repair exactly.

After this repair, the minimum among all 95 finite cases is 7/390, which
exceeds 1/153720. The largest squarefree core is 1239, and its finite odd-k
window ends at 3717. These finite windows cover all coefficient degrees by
the explicit polynomial-prefix and periodic-tail argument; they are not
cutoffs on the theorem's n.

## 7. Exhaustion of all cases and the uniform constant

Odd M, odd n with an even M, and an insufficient 2-exponent a<=v2(n) were
settled in Section 3. Large dyadic valuations were settled by (5). In the
remaining regime, every ordered odd-prime triple belongs to precisely one
of the following relevant ranges:

| Range | Proven lower bound |
|---|---:|
| p>=5 | 2221/36960 |
| p=3,q=5,r>=23 | 3/220 |
| p=3,q=7,r>=61 | 1/153720 |
| p=3,q>=11,r>=17 | 947/59840 |
| The 19 finite supports | at least 7/390 |

The only triple with p=3,q>=11 but r<17 is (3,11,13), already in the finite
list. The ranges therefore exhaust all choices of odd primes. Every bound
in the proof is at least 1/153720. This proves the theorem for all primes,
all exponents, and all n>=2.

## 8. Reproduction, dependencies, and outstanding catalogue work

Run from this directory:

```sh
python general_dyadic.py --output GENERAL_DYADIC_CERTIFICATE.json
```

The script uses only Python's standard library and exact integers and
rationals. It checks the six frozen author-file hashes from the two parent
packets before importing their construction routines. The coefficient
builder constructs each core by two independent algorithms, verifies the
integer polynomial identity establishing the inverse period, and does not
call a numerical approximation or random sampler.

The certificate includes the full finite support list, all core integer
polynomials and inverse periods, all 2470 class minima and witnesses, all 2565
raw vertex decompositions, the critical correlated repair, the 45 vertices
for the {3,5} base, and every generic rational anchor. The support list is
generated by exact primality checks inside the specified finite ranges.

The source of the 19-support reduction was a separate root-agent derivation;
this packet independently checked its inequalities, missing cases, and
finite computations before incorporating it. The initial odd-family and
fixed-support proofs remain unchanged.

The theorem supplies an infinite positive family of the exact complete
divisor average that appears in the catalogue target. It leaves the
growing-prime-cutoff problem unresolved once four or more odd primes are
present. It has not been submitted to the unchanged catalogue checker as a
Lean proof. Formalization and the unrestricted sign argument are separate
remaining tasks.
