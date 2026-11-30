# Exact canonical coefficients through 512 and a primitive obstruction at 196

## Results and limits

For the canonical normalized A086811 coefficients defined below, exact
rational computation gives

\[
\boxed{e_n>\frac1{81}>0\qquad(2\le n\le512).}
\tag{A}
\]

The minimum on this finite interval occurs at 211 and is exactly

\[
e_{211}=
\frac{26380207170840134861140277244826762273}
{2111119526352109016190783877766184960000}.
\tag{B}
\]

The complete ordinary Euler-partition coefficient restricted to partitions
whose parts have gcd one is a different quantity, denoted by \(a_n\).
The proposed stronger assertion that all these primitive coefficients are
nonnegative is false:

\[
\boxed{a_{196}=
-\frac{297525028481406550528162218414793}
{260632040290383829159356034292121600}<0.}
\tag{C}
\]

The original canonical coefficient \(e_{196}\) is positive. Thus (C)
refutes the particular primitive-positivity candidate, not the registered
A086811 nonnegativity target. On the full interval 2 through 512, 196 is
the only nonpositive primitive index.

There is also a weaker, precisely bounded positive result. For every prime
\(p\) and integer \(m\ge2\) satisfying \(pm\le512\),

\[
\boxed{e_{pm}-\frac{e_m}{p}>0.}
\tag{D}
\]

There are 936 such pairs. These differences are the complete ordinary
Euler-partition blocks containing at least one part not divisible by
\(p\). Removing the all-\(p\)-divisible block is therefore positive
through this interval even though imposing gcd one simultaneously for
all primes fails at 196. No assertion beyond the stated finite ranges
is made.

The certificate supplies all exact rational coefficients, including every
degree from 35 through 512, with the squarefree part, the entire prime-power
correction, and the integral catalogue normalization. The previous
contiguous range recorded in the continuation work was 2 through 34;
isolated full values at 53, 77, and 106 are comparisons inside this new
interval, not newly discovered endpoints. This is ordinary finite exact
certification. It supplies no all-index proof, Lean proof, or catalogue
acceptance. The unchanged catalogue checker was not run for this packet.

## 1. Pinned definitions and source attribution

The repository is `tharunekam/open-math-agents`. The two source snapshots
in `inputs/` are exact copies of these immutable files:

1. The w03 square-root factorization and exact prime-power accounting,
   [DEGREE_COMPLETE_UV_BALANCE.md](https://github.com/tharunekam/open-math-agents/blob/b08702192719d7539f333f5aa3bb0af4f3ea2413/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review/diagonal-uv-balance/DEGREE_COMPLETE_UV_BALANCE.md),
   commit `b08702192719d7539f333f5aa3bb0af4f3ea2413`, Git blob
   `0669a3e5e567b6d10d86f660423198e921570ad1`.
   The local SHA256 is
   `f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727`.
   Its equations (1), (2), (3), (5), (6), (8), and (9) provide the
   definitions and factorization used here.
2. The w10 ordinary Euler-partition scaling identity and primitive
   candidate,
   [CATALOGUE_PRIMITIVE_REDUCTION.md](https://github.com/tharunekam/open-math-agents/blob/dfe5a624d34189b99b7e46f9a1c1e0402154f66d/research/math-fleet/workers/w10/runs/20261130T040152Z/catalogue-primitive-reduction/CATALOGUE_PRIMITIVE_REDUCTION.md),
   commit `dfe5a624d34189b99b7e46f9a1c1e0402154f66d`, Git blob
   `7b8458c3bbf568101cc9f3d8a7f1e50f642aab37`.
   The local SHA256 is
   `47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556`.
   Its equations (1), (2), (3), (5), (6), (8), and (9) fix the exact
   candidate and normalization. Its candidate (P) is the assertion
   refuted in (C).

All products over \(p\) in this note are over primes. Define

\[
\Pi_n=\prod_{p\le n}p,\quad M_n=n\Pi_n,\quad
D_n=\prod_{p\le n}(1+1/p),\quad K_n=\prod_{p\le n}(p+1).
\]

Use the constant-one normalization

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad C_1(x)=1-x,
\qquad H_d(x)=\frac{C_d(x)+C_d(x)^{-1}}2-1.
\]

The canonical coefficient is

\[
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d(x)}d
\qquad(n\ge2).
\tag{1}
\]

The degree-one extension used only in formal transforms is \(e_1=0\).
The original catalogue expression is used only at its prescribed
indices \(n\ge2\). In the pinned normalization, for every permitted
auxiliary prime \(Q>n\),

\[
b(n,Q)=b_n=nK_n e_n.
\tag{2}
\]

In particular, the multiplier in (2) is positive. The code checks that
each displayed \(b_n\) is an integer; this finite check does not
replace the repository's already established all-index integrality
result. The \(d=1\) term is included with the exact normalization in
(1); the calculation does not silently substitute a different
degree-one cyclotomic convention.

More explicitly, the catalogue bridge pairs a polynomial
\(\Phi_d\) with \(\Phi_{dQ}\), where \(Q>n\). For \(d>1\)
and \(Q\nmid d\),
\(\Phi_{dQ}(x)=\Phi_d(x^Q)/\Phi_d(x)\), which agrees with
\(C_d^{-1}\) through degree \(n\). At \(d=1\), use the exact
identity

\[
\Phi_Q(x)=\frac{1-x^Q}{1-x}\equiv C_1(x)^{-1}
\pmod{x^{n+1}}.
\]

The polynomial coefficients of \(\Phi_1=x-1\) and \(C_1=1-x\)
are both zero at every \(n\ge2\). Their reciprocals, however,
differ in sign and are not interchangeable. The inverse term here comes
from \(\Phi_Q\), not from an unjustified replacement of
\(\Phi_1^{-1}\). This resolves the degree-one convention without
changing any coefficient used in this packet.

## 2. Why the square-root factorization retains every prime

For squarefree \(b\), put

\[
R_b=C_b^{\mu(b)}=\prod_{j\mid b}(1-x^j)^{\mu(j)},\qquad F_b=R_b^{-1}.
\]

Because \(\mu(b)=\pm1\), the symmetric pair is unchanged:
\(H_b=(R_b+F_b)/2-1\). Fix a global truncation degree \(N=512\).
Choose each prime \(p\le N\) independently with probability
\(1/(p+1)\); the resulting squarefree integer \(D\) has law

\[
\Pr(D=d)=\frac1{dD_N}
=\frac{\prod_{p\le N,\ p\nmid d}p}{K_N}.
\tag{3}
\]

Split all these primes into \(S=\{p:p\le\theta\}\) and
\(T=\{p:\theta<p\le N\}\), with
\(\theta\ge\lfloor\sqrt N\rfloor\). The first prime in \(T\)
has square greater than \(N\). Conditional on a selected small core
\(b\mid\prod_{p\in S}p\), a selected large part \(a\) satisfies

\[
R_{ba}=\prod_{f\mid a}R_b(x^f)^{\mu(f)}
\equiv R_b(x)\prod_{p\mid a}F_b(x^p)
\pmod{x^{N+1}},
\tag{4}
\]

and the same identity with \(R,F\) interchanged holds for \(F_{ba}\).
Every divisor \(f\) containing at least two primes of \(T\) exceeds
\(N\), so exactly those substitution factors are inert to this degree.
This deletes no additive cross terms: a term of degree \(p+q\le N\)
from two retained factors is included by ordinary polynomial
multiplication.

Averaging the selected large primes gives the two integer products

\[
R_b(x)\prod_{p\in T}\bigl(p+F_b(x^p)\bigr),\qquad
F_b(x)\prod_{p\in T}\bigl(p+R_b(x^p)\bigr).
\tag{5}
\]

The sum of (5), multiplied by
\(w_b=\prod_{p\in S,\ p\nmid b}p\), is the core's numerator
over the common denominator \(2K_N\). Subtracting the constant term
implements the \(-1\) in \(H_b\); all positive-degree coefficients
are unchanged. Every prime at most 512 is retained. There are 97,
ending at 509. The cutoff-22 computation uses 256 small cores and all
89 remaining primes. The cutoff-23 computation uses 512 small cores
and all 88 remaining primes.

A single global cutoff is valid for every smaller coefficient:
\(R_{bp}=R_b/R_b(x^p)\) and its dual imply that adjoining a prime
\(p>k\) leaves coefficients through degree \(k\) unchanged.
Consequently averaging at cutoff \(N\) gives the same degree-\(k\)
coefficient as averaging at its own cutoff \(k\). This stability
holds even if such a high prime is forced to be selected. Its selection
probability, when required by a larger-cutoff divisor restriction,
must nevertheless still be included.

## 3. Why every prime-power and divisor-scale contribution is included

The exact prime-power substitution is

\[
C_d(x)=C_{\operatorname{rad}(d)}\bigl(x^{d/\operatorname{rad}(d)}\bigr).
\tag{6}
\]

Write \(d=ar\), where \(r=\operatorname{rad}(d)\). A nonzero
degree-\(n\) contribution requires \(a\mid n\). Conversely,
the contributing divisors of \(M_n\) are in bijection with the pairs

\[
a\mid n,\qquad r\mid\Pi_n,\qquad\operatorname{rad}(a)\mid r.
\]

Indeed \(v_p(a)\le v_p(n)\), and the forced extra occurrence of
each prime dividing \(a\) is precisely the additional primorial
factor in \(M_n\). Thus, with
\(A=\{p:p\mid a\}\),

\[
e_n=\sum_{a\mid n}\frac1a
\mathbb E\!\left[\mathbf1_{A\subseteq\operatorname{supp}(D)}
[x^{n/a}]H_D\right]
=\sum_{a\mid n}
\frac{h_{n/a}[A]}{a\prod_{p\mid a}(p+1)}.
\tag{7}
\]

Here \(h_k[A]\) denotes the conditional squarefree mean with all
primes of \(A\) included. The expectation in the middle of (7)
is a joint, unnormalized expectation. This distinction explains the
denominators used by the implementation.

After (5), a superset sum over all small cores containing a specified
small-prime set \(A_S\) gives the numerator of that joint event
over \(2K_N\). It already includes every forced small-prime selection
probability. If a forced prime \(p\mid a\) is large, then

\[
p>\sqrt N,\quad a\ge p
\quad\Longrightarrow\quad p>N/a\ge n/a.
\]

It is inert at the lower coefficient degree. Independence therefore
adds exactly its probability \(1/(p+1)\), without altering that
coefficient. The implementation's denominator is precisely

\[
2K_N\,a\prod_{\substack{p\mid a\\p>\theta}}(p+1).
\tag{8}
\]

All scales \(1\le a\le N/2\) are enumerated, and for each one all
lower degrees \(2\le k\le\lfloor N/a\rfloor\) contribute to
index \(ak\). Thus every term of (7) with lower degree at least two
appears once and only once. The remaining case is lower degree one.
For every small core, \([x]R_b=-1\) and \([x]F_b=1\), so
\([x]H_b=0\); the same is true after any forced prime choices.
The omitted term \(a=n\) is therefore exactly zero, including at
prime indices. Constant terms cannot enter these positive-degree
substitutions.

No sign is imposed on an individual core or power correction. For
example, the certificate reproduces the negative prime-power correction
\(-19/1008\) at degree 14. Only their complete canonical sum is
tested for positivity.

## 4. Exact arithmetic and the certificate

`canonical_interval.py` uses integer polynomial arrays for (5), integer
subset sums, and Python's exact `Fraction` arithmetic for (7). The
Euler factors defining \(R_b,F_b\) are applied by sparse integer
multiplication or formal division by \(1-x^j\). All operations are
truncated only after the degree that the final result requests.

Running

```bash
python3 canonical_interval.py --degree 512 --cutoffs 22 23
```

recreates `CANONICAL_INTERVAL_512.json`. Its two cutoff evaluations
must agree on every canonical coefficient and every squarefree
coefficient. These are author cross-checks of two finite decompositions,
not independent implementations. Runtime is optional diagnostic output
and is not a mathematical premise.

The JSON retains the complete prime list, immutable source bindings,
every core's two base-array hashes and weighted numerator hash, every
joint numerator hash, and a row for each divisor scale describing forced
small and large primes. Its coefficient rows have stable keys:

| Key | Meaning |
| --- | --- |
| `n` | Canonical degree, every integer from 2 through 512 |
| `e_n` | Exact full normalized coefficient (1) |
| `squarefree_h_n` | Exact complete squarefree mean |
| `prime_power_correction` | Exact difference of those two quantities |
| `catalogue_integer_b_n` | Exact integer in (2) |
| `primitive_a_n` | Exact primitive transform in section 5 |
| `primitive_integer_A_n` | Exact integer \(nK_na_n\) |
| `e_n_positive` | Direct sign of the exact rational |
| `primitive_positive` | Direct sign of the exact rational |

The rational values, not just their signs, are stored for all 511 rows.
The code also reconstructs every \(e_n\) from its primitive values
and checks exact integrality of both displayed integer normalizations.
It compares previously available full values at degrees 2 through 22,
53, 77, and 106. The separate independent numerical review uses signed
Newton recurrences for the core series, the reverse large-prime order,
and direct per-core scale accumulation rather than the author's
superset transform. Its own receipt records its exact scope and input
hashes. A second analytic review may be added without changing the
author files.

## 5. The precisely identified primitive candidate fails

Following the pinned w10 definition, an ordinary integer partition
\(\lambda\vdash n\), with multiplicities \(m_j\), has contribution

\[
W_n(\lambda)=\frac1{2D_n}\sum_{d\mid M_n}\frac1d
\left(
\prod_{j:m_j>0}(-1)^{m_j}\binom{u_{d,j}}{m_j}
+\prod_{j:m_j>0}(-1)^{m_j}\binom{-u_{d,j}}{m_j}
\right),
\]

where \(u_{d,j}=\mu(d/j)\) if \(j\mid d\), and is zero otherwise.
These are the direct Euler-factor partitions, not partitions in a
logarithmic expansion. The primitive coefficient is the full signed sum

\[
a_n=\sum_{\substack{\lambda\vdash n\\\gcd(\text{parts of }\lambda)=1}}
W_n(\lambda).
\tag{9}
\]

The source proves the exact canonical scaling law
\(W_{gm}(g\lambda)=W_m(\lambda)/g\). Partitioning by gcd and
applying finite Möbius inversion gives

\[
e_n=\sum_{g\mid n}\frac{a_{n/g}}g,
\qquad
a_n=\sum_{g\mid n}\frac{\mu(g)}g e_{n/g}.
\tag{10}
\]

Since \(196=2^2 7^2\), only four squarefree divisors contribute:

\[
a_{196}=e_{196}-\frac{e_{98}}2-\frac{e_{28}}7+\frac{e_{14}}{14}.
\tag{11}
\]

The independently recomputable exact input values are

| Index | Exact canonical coefficient |
| --- | --- |
| 14 | \(61/288\) |
| 28 | \(84047/483840\) |
| 98 | \(219331915233022223/1431045437630054400\) |
| 196 | \(22200220218846077411914958483556983/260632040290383829159356034292121600\) |

Substitution into (11) gives (C). Every input is a full coefficient
with its own canonical modulus and normalization. The scaling law, not
an assumption that these different moduli coincide, justifies their
appearance together in (11).

This result supersedes the preserved input note's historical sentence
that candidate (P) was "unproved and unrefuted" in that earlier work.
The immutable source remains unchanged so the exact original candidate
and the progress beyond its then-known range can both be inspected.

This rules out proving the registered target by asserting all complete
gcd-one blocks are nonnegative. It also rules out nonnegative exponents
in the specific formal Euler product

\[
\exp\!\left(\sum_{n\ge1}e_nx^n\right)
=\prod_{m\ge1}(1-x^m)^{-a_m},
\]

whose exponents are uniquely determined by (10). This is a different
series and a different obstruction from any factorization of
\(1+\sum e_nx^n\). There is no counterexample here to positivity of
the original \(e_n\).

## 6. A surviving single-prime complement, within the finite interval

The source scaling law implies that the entire block of partitions of
\(pm\) whose parts are all divisible by \(p\) is exactly \(e_m/p\).
Therefore

\[
B_{p,m}:=e_{pm}-e_m/p
=\sum_{\substack{\lambda\vdash pm\\
\text{at least one part is not divisible by }p}}W_{pm}(\lambda).
\tag{12}
\]

All 936 exact values with \(m\ge2\) and \(pm\le512\) are listed
under `single_prime_complements` in the certificate. Their minimum is
at \((p,m)=(2,128)\):

\[
\min B_{p,m}=
\frac{46112482153251645499789068514976663897633}
{15664506885532648900135616373025092403200000}>0.
\tag{13}
\]

The cases \(m=1\), if desired, reduce to the already listed prime
coefficients because \(e_1=0\). In particular, both individual
prime complements at the failed primitive index remain positive:

\[
B_{2,98}=
\frac{2227086220162366563143120323931447}
{260632040290383829159356034292121600},\qquad
B_{7,28}=
\frac{15732515106682112438441910541453943}
{260632040290383829159356034292121600}.
\]

Thus the finite evidence keeps the single-prime exclusion route distinct
from the refuted simultaneous primitive exclusion. A proof of a
corresponding all-index inequality would still need a new argument
using the exact canonical cutoff. The present packet makes no such
inference from a finite computation.

## Deliverables and next mathematical boundary

The complete result is the exact JSON together with the evaluator, this
proof note, and the two immutable source snapshots. Independent review
files are separate so the author bytes can remain frozen.

The numerical target has been verified through 512. The universal
registered sign problem remains open in this packet. The stronger
primitive candidate is now decisively refuted. The next precise
candidate is a sign or transfer argument for the full canonical block
\(B_{p,m}\) in (12), with every prime and all powers retained. Its
finite positivity is evidence for investigation, not its proof.
