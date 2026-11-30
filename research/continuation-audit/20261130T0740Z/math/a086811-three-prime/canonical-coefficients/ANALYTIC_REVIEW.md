# Independent analytic review of the canonical interval and primitive obstruction

## Conclusion and division of evidence

The factorization computes the prescribed canonical coefficient, with every
degree-relevant prime and every required prime-power contribution retained.
The primitive transform is exactly the complete signed contribution from
ordinary Euler partitions whose parts have gcd one. Its value at degree 196
is negative, while the canonical coefficient at that same degree is positive.
Consequently the auxiliary assertion that every primitive contribution is
nonnegative is false. The original all-index nonnegativity conjecture is not
refuted or proved by this result.

This is an independent analytic and source-mapping review. The separate
`independent_interval_review.py` has already recomputed every coefficient in
the interval 2 through 512, using signed Newton recurrences, direct accumulation
over scales and cores, and literal complete divisor sums at degrees 35, 36,
and 40. Its frozen `INDEPENDENT_REVIEW.json` is the numerical premise of this
review. No third interval evaluator or Lean run was performed. The small
companion checker to this note verifies source identities, the critical exact
four-term arithmetic, normalization, scope, and the boundary conditions used
in the analytic mapping.

## 1. Exact connection to the catalogue expression

Let

\[
P_n=\prod_{p\le n}p,\quad M_n=nP_n,\quad
D_n=\prod_{p\le n}(1+1/p),\quad Q_n=P_nD_n=\prod_{p\le n}(p+1).
\]

All products are over primes. The literal formula in the pinned
`AllIndexGuards.lean` uses, for every prime \(q>n\ge2\),

\[
b(n,q)=M_n\sum_{d\mid M_n}
\frac{[x^n]\Phi_d+[x^n]\Phi_{dq}}{2d}.
\]

Every prime dividing \(d\mid M_n\) is at most \(n\), so \(q\nmid d\).
For \(d>1\), the cyclotomic identity
\(\Phi_{dq}(x)=\Phi_d(x^q)/\Phi_d(x)\), together with the constant
coefficient one and \(q>n\), turns the second coefficient into that of the
reciprocal. At \(d=1\), handle the exception directly:

\[
\Phi_q(x)=\frac{1-x^q}{1-x},\qquad
C_1(x)=1-x,\qquad \Phi_1(x)=x-1.
\]

For \(n\ge2\), the polynomial coefficients of \(C_1\) and \(\Phi_1\)
are both zero, and \([x^n]\Phi_q=[x^n]C_1^{-1}=1\).
This argument does **not** replace \(\Phi_1^{-1}\) by \(C_1^{-1}\): those
reciprocals have opposite signs. The exceptional pair is checked directly.

With \(C_d=\prod_{j\mid d}(1-x^j)^{\mu(d/j)}\) and
\(H_d=(C_d+C_d^{-1})/2-1\), it follows that

\[
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d}{d},\qquad
b(n,q)=M_nD_ne_n=nQ_ne_n. 
\]

The scale \(nQ_n\) is strictly positive. Thus a negative canonical \(e_n\)
would refute the catalogue sign assertion, but a negative transform of the
\(e_n\) need not do so. Every constant-one series and its reciprocal have
opposite linear coefficients, so \([x]H_d=0\) for all \(d\). The convention
\(e_1=a_1=b_1=0\) is therefore valid for these formal identities. It does
not assert the value of the catalogue expression at its excluded endpoint.

This normalization agrees with the independently fetched pinned w03 and w10
notes. The all-index guard is used here to bind the literal statement and its
hypotheses; this review does not claim a new audit of its historical native run.

## 2. Why the square-root factorization retains the complete average

For squarefree \(d\), write

\[
R_d=C_d^{\mu(d)}=\prod_{j\mid d}(1-x^j)^{\mu(j)},\qquad F_d=R_d^{-1}.
\]

Then \(H_d=(R_d+F_d)/2-1\). Independent inclusion of each prime \(p\le N\)
with probability \(1/(p+1)\) gives each squarefree \(d\mid P_N\) weight
\(1/(dD_N)\). The common denominator of these weights is exactly \(Q_N\).

Split the primes into small \(S\) and large \(T\), where every product of
two distinct large primes exceeds \(N\). For selected products \(b\) from
the small primes and \(a\) from the large primes, the divisor identity is

\[
R_{ba}(x)=\prod_{f\mid a}R_b(x^f)^{\mu(f)}.
\]

If \(f\) contains two or more large primes, \(f>N\), so its factor is one
through degree \(N\). This yields

\[
R_{ba}\equiv R_b\prod_{p\mid a}F_b(x^p),\qquad
F_{ba}\equiv F_b\prod_{p\mid a}R_b(x^p)\pmod{x^{N+1}}.
\]

The discarded objects are divisor factors with degree at least the *product*
of two large primes. Cross terms whose degrees are *sums* of substituted
degrees remain in the multiplied products. The author code multiplies the
full truncated factors and retains those terms; it does not add one-prime
corrections in place of the product.

Averaging the independent large-prime choices gives factors
\((p+F_b(x^p))/(p+1)\) and \((p+R_b(x^p))/(p+1)\). Averaging small cores
with weight \(1/(bD_S)\) gives the exact complete squarefree mean. For the
two published cutoffs 22 and 23 at \(N=512\), the first large primes are
23 and 29 respectively, and the required product bound holds. Using a
global cutoff \(N\) for a coefficient of smaller degree \(n\) also causes
no error: adjoining \(p>n\) has no effect through degree \(n\), and its
two probability weights sum to one.

No positivity of an individual core, product factor, conditional mean, or
prime-power correction is used in this argument.

## 3. Exact reconstruction of prime-power contributions

Write \(r=\operatorname{rad}(d)\) and \(s=d/r\). The Euler exponents give

\[
C_d(x)=C_r(x^s),\qquad H_d(x)=H_r(x^s).
\]

For \(d\mid nP_n\), every valuation satisfies
\(v_p(s)=\max(v_p(d)-1,0)\le v_p(n)\), so \(s\mid n\).
Conversely every pair

\[
s\mid n,\quad r\mid P_n\text{ squarefree},\quad\operatorname{rad}(s)\mid r
\]

gives exactly one divisor \(d=sr\mid nP_n\) with \(d/\operatorname{rad}(d)=s\).
There is no omission or duplication. The coefficient contributes at degree
\(n/s\). Hence the scale contribution is \(1/s\) times the joint squarefree
expectation restricted to inclusion of every prime dividing \(s\).

The author's superset transform performs exactly this restriction for small
primes. For a large prime \(p\mid s\),

\[
n/s\le N/s\le N/p<p
\]

because \(p>\sqrt N\). Its inclusion does not change the lower-degree
coefficient, but its probability \(1/(p+1)\) must still be included.
The additional denominator in the code retains precisely that probability.
Omitting it would compute a different coefficient. There is no overlap with
the small-prime restriction. Since degree-one paired coefficients vanish,
scales above \(\lfloor N/2\rfloor\) contribute nothing to the interval.

These observations explain why the certificate's `e_n` rows are the complete
canonical values rather than only the `squarefree_h_n` rows.

## 4. The primitive transform means ordinary gcd-one partitions

For an ordinary Euler partition \(\lambda\) of \(n\), let \(T_\lambda(d)\)
be the sum of its contributions in the direct Euler expansions of \(C_d\)
and \(C_d^{-1}\), and put

\[
W_n(\lambda)=\frac1{2D_n}\sum_{d\mid nP_n}\frac{T_\lambda(d)}d.
\]

Suppose \(\lambda=g\nu\), with \(\nu\) a partition of \(m=n/g\).
A nonzero term requires \(g\mid d\). On writing \(d=gd'\), each Euler
exponent is unchanged, so \(T_{g\nu}(gd')=T_\nu(d')\). Moreover

\[
M_n/g=mP_n=M_m\prod_{m<p\le n}p.
\]

The factors on the right are coprime. Every extra prime exceeds every part
of \(\nu\). Multiplying a divisor by any selection of these extra primes
either preserves all Euler exponents or reverses all signs simultaneously.
The symmetric pair \(T_\nu\) is unchanged by that reversal. Their reciprocal
divisor weights sum to \(D_n/D_m\), cancelling the normalization change.
Therefore

\[
W_n(g\nu)=W_m(\nu)/g.
\]

Grouping all partitions by their unique gcd now proves

\[
e_n=\sum_{g\mid n}\frac{a_{n/g}}g,\qquad
a_n=\sum_{g\mid n}\frac{\mu(g)}g e_{n/g},
\]

where \(a_n\) is exactly the complete gcd-one ordinary Euler-partition sum.
The inverse follows by multiplying the first equation by \(n\) and applying
ordinary divisor Möbius inversion. It is not an independent conjectural
identification of a new numerical transform.

If a partition contributes nontrivially, every \(d/j\) for a part \(j\)
is squarefree. Their lcm is \(d/\gcd(\lambda)\). For primitive partitions
this implies that \(d\), and hence every part, is squarefree. This support
restriction does not force the signed primitive sum to be nonnegative.
The older note's candidate (P) is precisely that additional assertion.

## 5. Degree 196 and the logical conclusion

The only squarefree divisors of \(196=2^2 7^2\) are \(1,2,7,14\), so

\[
a_{196}=e_{196}-\frac{e_{98}}2-\frac{e_{28}}7+\frac{e_{14}}{14}.
\]

Substituting the independently checked values

\[
e_{98}=\frac{219331915233022223}{1431045437630054400},\qquad
e_{28}=\frac{84047}{483840},\qquad e_{14}=\frac{61}{288}
\]

and

\[
e_{196}=\frac{22200220218846077411914958483556983}
{260632040290383829159356034292121600}
\]

gives

\[
a_{196}=-\frac{297525028481406550528162218414793}
{260632040290383829159356034292121600}<0<e_{196}.
\]

Thus the preserved source note's primitive-positivity candidate is refuted.
Its exact scaling and inversion identities remain valid. The original
coefficient is larger than the primitive contribution because it includes
the other gcd classes as well. Multiplication by the positive factor
\(196Q_{196}\) preserves the respective signs: \(A_{196}<0<b(196,q)\).

The numerical receipt establishes strict canonical positivity for every
integer \(2\le n\le512\), with the stronger bound \(e_n>1/81\), and
that 196 is the only nonpositive primitive index in that interval.
It supplies no assertion about indices above 512.
Neither the original all-index sign conjecture nor a registered catalogue
parent is closed. The negative number is not a catalogue counterexample,
and no new kernel acceptance is asserted.

## 6. The finite single-prime complement has the stated partition meaning

The scaling lemma also gives a direct interpretation of
\(B_{p,m}=e_{pm}-e_m/p\): subtracting the entire block with every part
divisible by \(p\) leaves exactly those ordinary Euler partitions having
at least one part not divisible by \(p\). This uses the complete block,
not a sum over a chosen subfamily of partitions. Its condition is weaker
than gcd one, which excludes all common primes simultaneously.

The final numerical review checks all 936 pairs with \(p\) prime,
\(m\ge2\), and \(pm\le512\), finding every \(B_{p,m}>0\) and the
stated minimum at \((p,m)=(2,128)\). Both individual complements at
index 196 remain positive, consistently with the negative simultaneous
primitive exclusion. The mapping in equation (12) of the final author
note is correct. Neither this argument nor the finite table asserts an
all-index bound on \(B_{p,m}\).

## Source attribution and preservation

`analytic-sources/SOURCE_BINDINGS.json` binds fresh read-only fetches from
the selected repository at the exact commits referenced by the author:

- w03 `DEGREE_COMPLETE_UV_BALANCE.md`, commit
  `b08702192719d7539f333f5aa3bb0af4f3ea2413`: the exact supplied
  factorization snapshot, freshly fetched and matched byte for byte.
- w10 `CATALOGUE_PRIMITIVE_REDUCTION.md`, commit
  `dfe5a624d34189b99b7e46f9a1c1e0402154f66d`: the exact supplied
  primitive candidate snapshot, freshly fetched and matched byte for byte.
- w03 `LOG_MOMENT_REDUCTION.md`, commit
  `cc574d7f96c489e1baa4f93555c774268323b32c`: canonical normalization and
  the existing ordinary-partition weight formula.
- w10 `PRIME_POWER_REDUCTION.md`, commit
  `96c1569854090874e2fe296785bb217dbc508f45`: prime-power substitution,
  normalization and its distinct finite-modulus scope.
- `AllIndexGuards.lean`, commit
  `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`: the literal catalogue
  expression and index/prime hypotheses, explicitly separating sign from
  the earlier integrality obligation.

The copied factorization and primitive-reduction notes remain byte-for-byte
unchanged. In particular the older primitive note's statement that its
candidate was then unrefuted is a historical status statement, superseded
by this packet's negative value at 196. Its prior formulas and attribution
are preserved. Final author and reviewer identities are bound in
`ANALYTIC_REVIEW.json`; the companion checker is a reproducible receipt
and critical arithmetic check, not a formal proof checker.
