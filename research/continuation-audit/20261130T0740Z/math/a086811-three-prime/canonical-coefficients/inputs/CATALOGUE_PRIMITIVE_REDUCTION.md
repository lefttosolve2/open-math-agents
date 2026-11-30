# Catalogue-specific reduction to primitive Euler partitions

## Result and exact boundary

For the normalized A086811 coefficient \(e_n\), define \(a_n\) to be
the complete contribution from **ordinary Euler partitions whose parts
have gcd one**. The catalogue modulus gives the exact identities

\[
\boxed{e_n=\sum_{g\mid n}\frac{a_{n/g}}g,
\qquad
a_n=\sum_{g\mid n}\frac{\mu(g)}g\,e_{n/g}.}
\tag{1}
\]

More strongly, scaling every part of any ordinary Euler partition by
\(g\) divides its normalized contribution by exactly \(g\). Only
squarefree parts can contribute to the primitive sum. Thus all common
scaling and prime-power structure can be reconstructed from one sequence
of primitive signed sums.

This is a proved identity. The stronger assertion

\[
\boxed{a_n\ge0\quad\text{for every }n\ge2}
\tag{P}
\]

would imply catalogue nonnegativity, but **(P) remains an unproved and
unrefuted candidate in this work**. The existing exact coefficient data
through degree 14 yield positive \(a_n\) in that range only. No new
catalogue coefficient, modulus search, or degree scan was performed.

The proof below uses the prescribed modulus
\(M_n=n\operatorname{primorial}(n)\), not an arbitrary finite modulus.
It combines all ordinary Euler-partition contributions of gcd one. It
does not revive positivity of individual partitions, fixed logarithmic
orders, or the previously refuted logarithmic dilation blocks.

These are ordinary mathematical deductions. No new Lean check, catalogue
acceptance, full sign theorem, or novelty claim is made.

## 1. Normalization and the degree-one convention

For \(n\ge1\), put

\[
P_n=\prod_{p\le n}p,\qquad
M_n=nP_n,\qquad
D_n=\prod_{p\le n}\left(1+\frac1p\right),\qquad
Q_n=\prod_{p\le n}(p+1)=P_nD_n.
\]

All products here and below are over primes. Use

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},
\qquad C_1(x)=1-x.
\]

Define the normalized symmetric coefficient by

\[
e_n=\frac1{2D_n}\sum_{d\mid M_n}
\frac{[x^n](C_d+C_d^{-1})}{d}.
\tag{2}
\]

For \(n\ge2\), this is the catalogue normalization already established
in the source notes: for every allowed auxiliary prime \(q>n\), the
catalogue rational expression \(b(n,q)\), denoted here by \(b_n\), is

\[
b_n=nQ_n e_n.
\tag{3}
\]

The value in (2) at degree one is zero. Accordingly set
\(e_1=b_1=0\) for the formal identities in this note. This is a
**normalized extension**, not an assertion that the unnormalized
catalogue cyclotomic formula has value zero at its excluded endpoint.
The difference between \(C_1=1-x\) and \(\Phi_1=x-1\) has no effect
in degrees at least two.

## 2. Ordinary Euler-partition contributions

Let \(\lambda\) be an ordinary integer partition of \(n\), with
multiplicity \(m_j\) for the positive part \(j\). Put

\[
u_{d,j}=\begin{cases}\mu(d/j),&j\mid d,\\0,&j\nmid d.\end{cases}
\]

Its paired contribution before the divisor weight is the integer

\[
T_\lambda(d)=
\prod_{j:m_j>0}(-1)^{m_j}\binom{u_{d,j}}{m_j}
+\prod_{j:m_j>0}(-1)^{m_j}\binom{-u_{d,j}}{m_j}.
\tag{4}
\]

The binomial coefficients at \(-1\) are the ordinary formal-series
ones: \(\binom{-1}{m}=(-1)^m\). Expanding the Euler factors in
\(C_d\) and \(C_d^{-1}\) gives

\[
[x^n](C_d+C_d^{-1})=\sum_{\lambda\vdash n}T_\lambda(d).
\]

Define

\[
W_n(\lambda)=\frac1{2D_n}\sum_{d\mid M_n}\frac{T_\lambda(d)}d.
\tag{5}
\]

Then \(e_n=\sum_{\lambda\vdash n}W_n(\lambda)\). All sums are finite.
These are partitions from the direct Euler-factor expansion. They are
not the partitions of logarithmic factors used in the even-order moment
expansion.

Two observations from (4) will be used. First, if any part \(j\) fails
to divide \(d\), its positive multiplicity makes both products zero.
Second, reversing every \(u_{d,j}\) simultaneously leaves
\(T_\lambda(d)\) unchanged, since it merely swaps its two products.
The second observation requires the complete symmetric pair; it is not
a sign claim about either product separately.

## 3. Homogeneity under scaling all parts

**Lemma.** Let \(g,m\ge1\), let \(\nu\vdash m\), and let \(g\nu\)
be the partition of \(gm\) obtained by multiplying every part by \(g\).
Then

\[
\boxed{W_{gm}(g\nu)=\frac{W_m(\nu)}g.}
\tag{6}
\]

**Proof.** Write \(n=gm\). A nonzero contribution to
\(T_{g\nu}(d)\) requires every part of \(g\nu\) to divide \(d\),
so in particular \(g\mid d\). Write \(d=gd'\). Directly from (4),

\[
T_{g\nu}(gd')=T_\nu(d').
\]

Moreover, \(g\mid M_n\), and

\[
\frac{M_n}{g}=mP_n
=M_m L_{m,n},\qquad
L_{m,n}=\prod_{m<p\le n}p.
\tag{7}
\]

The two factors on the right are coprime: every prime factor of \(M_m\)
is at most \(m\). Consequently every divisor \(d'\) has a unique
form \(ht\), with \(h\mid M_m\), \(t\mid L_{m,n}\).

Each part \(j\) of \(\nu\) is at most \(m\). Thus \(j\mid ht\)
if and only if \(j\mid h\). In that case

\[
\mu(ht/j)=\mu(t)\mu(h/j),
\]

because all prime factors of \(t\) exceed \(m\). The squarefree
integer \(t\) has \(\mu(t)=\pm1\). It therefore either preserves
every Euler exponent or reverses all of them. By the symmetric-pair
observation,

\[
T_\nu(ht)=T_\nu(h).
\]

Substituting into (5) now gives

\[
\begin{aligned}
W_n(g\nu)
&=\frac1{2gD_n}
\sum_{h\mid M_m}\frac{T_\nu(h)}h
\sum_{t\mid L_{m,n}}\frac1t\\
&=\frac1{2gD_n}
\sum_{h\mid M_m}\frac{T_\nu(h)}h
\prod_{m<p\le n}\left(1+\frac1p\right)
=\frac{W_m(\nu)}g,
\end{aligned}
\]

since the last product is exactly \(D_n/D_m\). This proves (6).
The case \(m=1\) is included; its single partition has paired linear
contribution zero. ∎

This proof pinpoints the special role of the catalogue modulus. After
dividing by \(g\), the change from the smaller catalogue modulus
\(M_m\) consists exactly of new primes larger than every part of the
smaller partition. Their effects cancel against the normalizer. No
arbitrary-modulus positivity or missing-prime assumption is used.

**Divisibility-block corollary.** For \(g\mid n\), the complete
ordinary Euler-partition block in which every part is divisible by \(g\)
has contribution

\[
\boxed{
\sum_{\substack{\lambda\vdash n\\g\mid\text{every part of }\lambda}}
W_n(\lambda)=\frac{e_{n/g}}g.}
\tag{8}
\]

This follows by summing (6) over all partitions of \(n/g\). It is
an identity, not an unconditional sign theorem for an unknown coefficient.

## 4. Primitive partitions and Möbius inversion

Define

\[
a_n=\sum_{\substack{\lambda\vdash n\\\gcd(\text{parts of }\lambda)=1}}
W_n(\lambda).
\tag{9}
\]

The definition gives \(a_1=0\). Every partition of \(n\) has a unique
gcd \(g\mid n\), and division of every part by \(g\) gives a unique
primitive partition of \(n/g\). Applying (6) to these disjoint classes
proves the first identity of (1).

For clarity, multiply that identity by \(n\):

\[
ne_n=\sum_{m\mid n}ma_m.
\]

Ordinary finite Möbius inversion gives
\(na_n=\sum_{g\mid n}\mu(g)(n/g)e_{n/g}\), proving the second
identity of (1), with the exact factor \(1/g\).

There is a useful refinement of the primitive support. Let
\(G=\gcd(\lambda)\), \(L=\operatorname{lcm}(\lambda)\), and
\(R=L/G\). If \(T_\lambda(d)\ne0\), then every part divides \(d\)
and every quotient \(d/j\) is squarefree; otherwise some positive
multiplicity has a zero Euler exponent. Their least common multiple is
\(d/G\), so \(d/G\) is squarefree. Since \(L\mid d\), this implies
that \(R\) is squarefree.

In particular, when \(G=1\), \(L\) is squarefree, and hence **every
part is squarefree**. Thus (9) may be restricted to primitive partitions
into squarefree parts without changing its value. The surviving terms
are still signed.

The existing ordinary-partition formula makes the remaining signed sum
particularly explicit:

\[
W_n(\lambda)=
\begin{cases}
\displaystyle\frac{T_\lambda(L)}{2G\prod_{p\mid R}(p+1)},
&R\text{ squarefree},\\[6pt]
0,&R\text{ not squarefree}.
\end{cases}
\tag{10}
\]

Here is a direct check of its saturated divisor range. In the squarefree
case write \(d=Lh\). The condition that \(d/G=Rh\) be squarefree
is precisely that \(h\) be squarefree and coprime to \(R\).
Since \(G\mid n\), the exponent of each prime in \(G\) is at most
its exponent in \(n\). Multiplication by the extra copy in \(P_n\)
therefore permits every \(h\mid P_n/R\), including primes already
dividing \(G\) but not \(R\). Conversely these are all the admissible
\(h\). For each one, \(\mu(h)\) reverses all Euler exponents together,
so \(T_\lambda(Lh)=T_\lambda(L)\). The weighted sum in (5) is

\[
\frac{T_\lambda(L)}{2D_n L}
\prod_{\substack{p\le n\\p\nmid R}}\left(1+\frac1p\right)
=\frac{T_\lambda(L)}{2G\prod_{p\mid R}(p+1)},
\]

as claimed. Formula (10) was already present in the w03 sign notes; the
primitive convolution records its consequence after grouping all gcds
and all prime supports, rather than imposing a sign on an individual
support group.

## 5. Formal generating function and integer form

Put \(E(x)=\sum_{n\ge1}e_nx^n\). Equation (1) is equivalently

\[
\boxed{E(x)=-\sum_{m\ge1}a_m\log(1-x^m).}
\tag{11}
\]

Each coefficient uses only divisors of its degree, so this is a formal
identity over \(\mathbb Q\), with no analytic convergence assumption.
Equivalently,

\[
\exp(E(x))=\prod_{m\ge1}(1-x^m)^{-a_m}.
\tag{12}
\]

The rational powers in (12) are defined by their formal logarithms.
Equation (12) does not assert that its exponents are nonnegative.

Define

\[
A_n=nQ_na_n,\qquad b_n=nQ_ne_n.
\]

Using the separately checked integrality of the catalogue values
\(b_n\) for \(n\ge2\), and the convention \(b_1=0\), gives

\[
\boxed{
A_n=\sum_{g\mid n}\mu(g)\frac{Q_n}{Q_{n/g}}b_{n/g}\in\mathbb Z,
\qquad
b_n=\sum_{g\mid n}\frac{Q_n}{Q_{n/g}}A_{n/g}.}
\tag{13}
\]

Indeed,

\[
\frac{Q_n}{Q_{n/g}}=\prod_{n/g<p\le n}(p+1)
\]

is a positive integer. Thus primitive nonnegativity may equivalently be
stated as \(A_n\ge0\); if proved, the second formula in (13) would
yield catalogue nonnegativity using only positive integer weights.
This is an ordinary consequence of the checked integrality theorem,
not a new kernel-checked declaration.

## 6. Exactly what the bounded existing data say

The input is the existing w03 `certificates.json` at immutable commit
`cc574d7f96c489e1baa4f93555c774268323b32c` in
`tharunekam/open-math-agents`. Its `normalization_bridge.rows` already
contains the exact \(e_n\) for \(2\le n\le14\). The present script
reads those rational numbers, checks the input SHA256 and Git blob, and
applies (1) and (13). It does not recompute the source coefficients or
extend their degree range.

| \(n\) | Existing \(e_n\) | Derived \(a_n\) | Derived integer \(A_n\) |
|---:|---:|---:|---:|
| 2 | 1/2 | 1/2 | 3 |
| 3 | 1/6 | 1/6 | 6 |
| 4 | 1/3 | 1/12 | 4 |
| 5 | 1/8 | 1/8 | 45 |
| 6 | 7/24 | 1/24 | 18 |
| 7 | 1/18 | 1/18 | 224 |
| 8 | 7/24 | 1/8 | 576 |
| 9 | 19/144 | 11/144 | 396 |
| 10 | 31/160 | 1/32 | 180 |
| 11 | 1/16 | 1/16 | 4752 |
| 12 | 55/192 | 65/576 | 9360 |
| 13 | 13/288 | 13/288 | 56784 |
| 14 | 61/288 | 227/2016 | 152544 |

Every row reconstructs the input through the inverse rational and integer
transforms. The derived values are positive, but this is not a proof of
(P). Their numerical premises are the existing source certificate;
independent fresh computation of those premises is outside this packet.

At degree 14, the ordinary Euler partitions separate by gcd as

\[
\boxed{\frac{61}{288}
=\frac{227}{2016}+\frac1{36}+\frac1{14}.}
\tag{14}
\]

The second term is the complete ordinary all-even-part block
\(e_7/2\); the third is the all-parts-divisible-by-seven block
\(e_2/7\). Their intersection, the singleton partition \((14)\),
has zero contribution. The first term is the primitive gcd-one block.

The previously reviewed value \(-25/9216\) concerns the all-even-part
block in the **logarithmic moment expansion**, whose notion of a part is
different. It therefore does not contradict (8) or (14). No positivity
of that logarithmic block is inferred from the present identity.

Reproduce only the transform of the existing data with

```sh
PYTHONDONTWRITEBYTECODE=1 python check_existing_coefficients.py
```

The output is `EXISTING_COEFFICIENT_TRANSFORM.json`. All arithmetic uses
integers and `Fraction`; no floating point is used.

## 7. Remaining sign obligation and provenance

The reduction removes the common scaling of Euler partitions and the
associated prime-power bookkeeping. What remains in (P) is the complete
primitive, squarefree-part signed sum from (9)–(10), across all supports
and multiplicities. It is not termwise positive: the primitive partition
\((2,1)\) already contributes \(-1/3\), while \((1,1,1)\) contributes
\(1/2\), giving \(a_3=e_3=1/6\) only after summation.

At a prime index \(n\), \(a_n=e_n\), so the reduction does not by
itself solve even the prime-index case. At a prime-power index,
\(a_{p^r}=e_{p^r}-e_{p^{r-1}}/p\); this is a new way to state a
required comparison, not a proof of it. Positivity for *moduli* with at
most two prime factors in the earlier packet is a different assertion:
the catalogue modulus for a large prime-power *index* contains every
prime up to that index.

The Möbius signs in the inverse transform also show why (P) is a stronger
sufficient route. Nonnegativity of all \(e_n\), if known, would not
formally imply it merely by inversion. Accordingly this packet labels
primitive positivity as a candidate, not as an equivalent settled theorem.

The following existing work was read to avoid duplicating a route:

- The local logarithmic reduction, negative individual moment, negative
  fourth-order group, and negative logarithmic all-even block.
- The w03 logarithmic reduction, fixed-excess theorem, and excess-seven
  corollary at the immutable commit cited above. Their previous results
  are not re-audited or claimed as new here.
- The normalized large-prime and prime-exponent stabilization argument
  already used in the 2-adic transfer note. The present proof applies the
  large-prime cancellation to each ordinary partition, which supplies
  the stronger homogeneity statement needed for gcd grouping.

The relevant same-repository source is
[`LOG_MOMENT_REDUCTION.md`](https://github.com/tharunekam/open-math-agents/blob/cc574d7f96c489e1baa4f93555c774268323b32c/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/LOG_MOMENT_REDUCTION.md),
especially its ordinary-partition formula in section 7.1. Its Git blob is
`4e666197ea8588a0966a9cc21ec5ffe9ce5fd14b`, SHA256
`6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.
The existing arithmetic input has Git blob
`b19d85024213bdd4189a8416df292bd6d7250ef4`, SHA256
`a9ed376a88c570ad263cc58859b5ac36074f6a6efc1b67801de3eb3f5fc97692`.
The exact input needed to replay the bounded transform is recorded in
`INPUT_BINDING.json`; the accompanying copy is
`inputs/w03_certificates.json`. The copied explanatory notes were read
for context and are not required by the reproduction script.

The all-index integrality premise in (13) is the separately verified
integration at commit `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`, native
run `46362039687`, in the same repository. Its frozen source and evidence
were not modified or rechecked for this corollary.

Only bounded read operations at the specified same-repository commit and
new local files were used. No GitHub mutation, control update, Lean run,
external-project refresh, or modification of a frozen packet occurred.
