# Canonical cutoff, factorial reformulation, and a lifted prefix obstruction

Status: ordinary formal-series arguments and exact integer checks. This
packet distinguishes the catalogue's prescribed modulus from unrestricted
moduli. It does not claim general A086811 positivity, a negative catalogue
coefficient, an explicit negative degree for the inherited obstruction,
or a Lean kernel check.

## 1. Definitions and what is inherited

Use

\[
C_1=1-x,\quad C_d=\Phi_d\ (d>1),\quad
h_d(k)=[x^k](C_d+C_d^{-1})/2,\quad
s_M(n)=\sum_{d\mid M}h_d(n)/d.
\]

Let

\[
M_n=n\operatorname{primorial}(n)
=\prod_{p\le n}p^{v_p(n)+1}\qquad(n\ge2).
\]

The registered coefficient bridge is b(n,Q)=M_n*s_{M_n}(n) for prime Q>n.
The all-index integrality result is separate and already verified; this
packet concerns the remaining sign issue.

The prime-power substitution and stabilization at exponent v_p(n)+1 are
existing results in the pinned w10 prime-power packet. The high-prime
congruence is the existing prime-cutoff mechanism. Sections 2--3 combine
these into a precise modulus reduction and record a factorial
reformulation. Section 5 gives a further corollary of the existing
ten-prime Fourier obstruction. No literature novelty claim is made.

The two source inputs are preserved verbatim in `inputs/` and pinned to
repository commit `96c1569854090874e2fe296785bb217dbc508f45`:

| Source | Git blob SHA | File SHA256 |
|---|---|---|
| `inputs/FINITE_MODULUS_OBSTRUCTION.md` | `c122a7dc9869613d92bfe1e3cecd7e3921570271` | `823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521` |
| `inputs/PRIME_POWER_REDUCTION.md` | `a8488c1f7368f445ae8786fca6dc0e11b81f21ef` | `5b6a775bf6066e4ea630b6dcd37e090e8aaca1b8346f61fd6b69158b0f701c50` |

Exact upstream paths:

* [Fourier obstruction, pinned source](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md).
* [Prime-power reduction, pinned source](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md).

The script checks both copied-input hashes before running. It does not
rerun the large Fourier certificate or pretend to identify its unknown
negative coefficient degree.

## 2. Exactly which parts of a modulus affect a fixed degree

For a positive integer M and n>=2 define

\[
R_n(M)=\prod_{\substack{p\mid M\\p\le n}}
p^{\min(v_p(M),v_p(n)+1)},\qquad
H_n(M)=\prod_{\substack{p\mid M\\p>n}}\left(1+\frac1p\right).
\]

**Exact reduction.**

\[
\boxed{s_M(n)=H_n(M)\,s_{R_n(M)}(n).}
\tag{1}
\]

Here R_n is a useful uniform reduction, not a claim that different reduced
moduli can never have coincident coefficients.

### Proof of exponent truncation

If p is prime and p does not divide d, the Euler product gives

\[
C_{p^e d}(x)=C_{pd}(x^{p^{e-1}}),\qquad e\ge1.
\]

The same substitution holds for the reciprocal and hence for h. If
e>v_p(n)+1, the scale p^{e-1} does not divide n, and the degree-n coefficient
vanishes. Thus exponents above v_p(n)+1 may be removed from the modulus
without changing s_M(n). This is the existing stabilization result.

### Proof of the high-prime multiplier

If p>n and p does not divide d, then

\[
C_{pd}(x)=\frac{C_d(x^p)}{C_d(x)}
\equiv C_d(x)^{-1}\pmod{x^{n+1}}.
\]

Taking the reciprocal interchanges the two terms, so h_pd(n)=h_d(n).
For p-powers e>=2 the scale p^{e-1}>n makes the coefficient zero.
Consequently, for p not dividing N and every a>=1,

\[
\boxed{s_{p^aN}(n)=\left(1+\frac1p\right)s_N(n)\quad(p>n).}
\tag{2}
\]

The exponent a does not introduce a full geometric weight sum at positive
degree. Only exponents zero and one survive. This also holds at d=1,
because the convention C_1=1-x makes the same quotient identity valid.
Applying these reductions one prime at a time proves (1).

If D(M)=product_{p|M}(1+1/p), using distinct primes, (1) also gives

\[
\frac{s_M(n)}{D(M)}=\frac{s_{R_n(M)}(n)}{D(R_n(M))}.
\tag{3}
\]

D(M) is not generally the full divisor-weight sum when M has prime powers.

### The saturated class relevant to the catalogue

If M_n divides M, then R_n(M)=M_n. Hence

\[
s_M(n)=H_n(M)s_{M_n}(n),\qquad H_n(M)>0.
\tag{4}
\]

Thus the canonical sign equals the sign at every modulus containing all
the required prime powers. Raising already saturated exponents changes
nothing; adding primes above n only multiplies by a positive number.
This does not permit filling missing primes below n by a monotonicity
argument. For example, exact coefficients give

\[
s_1(4)=\frac12>\frac13=s_3(4),
\qquad
s_2(6)=\frac34>\frac58=s_4(6)=s_8(6).
\tag{5}
\]

Adding a relevant prime can decrease the coefficient, and raising an
exponent to its effective threshold can decrease it too. These examples
are positive quantities demonstrating failed monotonicity, not catalogue
counterexamples.

## 3. An exact factorial reformulation

**Factorial identity.** For every n>=2,

\[
\boxed{s_{n!}(n)=s_{M_n}(n).}
\tag{6}
\]

This turns the sign target into the equivalent statement

\[
[x^n]\sum_{d\mid n!}\frac{C_d(x)+C_d(x)^{-1}}{2d}\ge0
\quad(n\ge2).
\tag{7}
\]

It is a reformulation, not a proof of the inequality.

If n is composite, M_n divides n!. Indeed, a prime p<=n not dividing n
appears at least once in n!. If n=p^t u with p not dividing u and t>=1,
there are two cases. When u>=2,

\[
v_p(n!)\ge\lfloor n/p\rfloor=p^{t-1}u\ge2^t\ge t+1.
\]

When u=1, compositeness means t>=2, and

\[
v_p(n!)=1+p+\cdots+p^{t-1}\ge2^t-1\ge t+1.
\]

Thus every required exponent is present. No prime above n divides n!,
so equation (4) gives equality without an extra multiplier.

If n=p is prime, truncation reduces p! to P=primorial(p), while M_p=pP
has one additional p-power. Write P=pN with p not dividing N. The new
divisors have the form p^2d, d|N, and

\[
h_{p^2d}(p)=h_{pd}(1)=0.
\]

The last equality holds because a unit-constant formal series and its
reciprocal have opposite linear coefficients. Hence s_{pP}(p)=s_P(p),
which finishes (6), including p=2. This is why divisibility M_n|n! is not
needed in the prime-degree case.

The factorial form may be useful for a combinatorial construction tied to
the degree n. No such construction or coefficient-positivity argument is
claimed here.

## 4. What the completed positive families do and do not cover

The independently reviewed auxiliary results in this work establish:

| Proven family | Uniform degree range | Direct relation to canonical moduli |
|---|---|---|
| Any M with at most three distinct odd primes, arbitrary 2-power | Every n>=2 | n=2,...,10 |
| Odd M=3^a5^b7^c r^d, r>7 prime | Every n>=2 | Odd parts at n=11,12 |
| One factor of 2 times that four-odd-prime family | Every n>=2 | Additionally n=11 |

At n=12 the canonical modulus has additional powers of 2, outside the
last corollary. At n>=13 its odd prime support contains at least
3,5,7,11,13. Allowing an arbitrary fourth prime r does not yield arbitrarily
large canonical indices, because the primorial then contains the smaller
intermediate primes as well. All listed canonical indices were already
inside the previous finite check through n=34.

These families are genuine all-degree and all-power results about the same
complete divisor average. They are building blocks, not a completion of
the growing-cutoff sign problem. The existing ten-prime obstruction does
not locate the smallest number of odd prime factors for which unrestricted
positivity can fail, and nothing here asserts such minimality.

## 5. The inherited obstruction also produces negative prefix coefficients

The pinned w10 theorem proves that for

\[
M_*=100280245065
=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31,
\]

there exists an integer n_* satisfying

\[
100280245067=M_*+2\le n_*\le2M_*-1=200560490129,
\qquad s_{M_*}(n_*)<-\frac{29}{4}.
\tag{8}
\]

The theorem proves existence by its exact Fourier inequality. Neither that
source nor this packet identifies a particular n_*.

The exact integer

\[
q=200560490131=2M_*+1
\]

is prime. The new script checks that it is odd and that none of the
223,919 odd integers from 3 through floor(sqrt(q))=447839 divides it.
This is exhaustive exact trial division, not a probabilistic primality
test. Equation (8) implies n_*<=q-2<q.

Apply the high-prime identity (2). At the explicit modulus

\[
M'=qM_*=20112255100693193953515
\]

the same inherited degree satisfies

\[
2\le n_*<q<M',\qquad
s_{M'}(n_*)=\left(1+\frac1q\right)s_{M_*}(n_*)
<-\frac{29}{4}.
\tag{9}
\]

Thus unrestricted positivity can fail below the modulus, not merely in
the next periodic tail of a fixed smaller modulus.

An even example follows from the exact positive parity multiplier for odd
M':

\[
s_{2M'}(n)=\left(1+\frac{(-1)^n}{2}\right)s_{M'}(n).
\]

At

\[
2M'=40224510201386387907030
\]

there is consequently the same n_*<2M' with

\[
s_{2M'}(n_*)<-\frac{29}{8}.
\tag{10}
\]

Both multipliers are positive; the worst possible parity multiplier for
this upper bound is 1/2. No parity of n_* has been invented.

For every a>=1, equation (2) also gives the exact equality

\[
s_{q^aM_*}(n_*)=\left(1+\frac1q\right)s_{M_*}(n_*).
\tag{11}
\]

The modulus can therefore be made arbitrarily large at this one fixed
existential degree while its coefficient remains negative. The analogous
even family 2q^aM_* remains negative too. A condition based only on making
the modulus larger than the degree, even by an arbitrarily large amount,
cannot replace the canonical prime and exponent conditions.

### Why this is not a canonical counterexample

Prime 37 is below every possible n_* in (8), but it divides neither M'
nor 2M'. Therefore neither lifted modulus is a multiple of M_{n_*}. The
large added prime q is above the degree and changes no normalized active
coefficient data. The missing small primes are the structural distinction.

Conversely, M_* itself is a divisor of the canonical M_{n_*}, since all
its prime factors are at most 31<n_*. It is also a divisor of n_*!. Thus
the canonical modulus and factorial modulus have a divisor submodulus
with a negative coefficient at that same degree. A proof that requires
every divisor average or every early odd-prime prefix to stay nonnegative
would demand a false intermediate statement. The final aggregate at the
complete degree-dependent cutoff may still be nonnegative; that is the
unresolved catalogue claim.

## 6. Reproduction and evidence boundaries

Run:

```sh
python canonical_cutoff.py --output CUTOFF_CERTIFICATE.json
```

The script uses a new direct divisor Euler-product implementation rather
than importing a preceding coefficient routine. It checks:

* 1,408 arbitrary small-modulus instances of (1) and (3);
* 33 saturated extensions of canonical moduli at n=2,...,12;
* 15 factorial equalities at n=2,...,16, including both prime and composite
  boundary mechanisms;
* the exact nonmonotonicity and high-prime-power examples in Section 2;
* the prime lift q by exhaustive trial division, both explicit lifted
  moduli, and all range and missing-prime inequalities.

These finite coefficient checks corroborate the all-index arguments; they
are not substituted for them. The prefix-obstruction conclusion inherits
only the clearly pinned existence assertion (8). The certificate records
`explicit_witness_degree: null`, the full permitted interval, and the
source premise. It does not evaluate s_{M_*}(n_*) at an unknown n_*.

The remaining mathematical task is a sign argument that uses the full
canonical cutoff (or, equivalently, the exact factorial form (7)) and can
handle signed intermediate averages. Neither arbitrary-modulus positivity,
divisor-prefix positivity, a large-modulus condition, nor unproved prime
inclusion monotonicity can supply that step.
