# The canonical single-prime transfer and its dyadic reduction

## Scope

This note proves an exact all-index identity for the complete canonical
ordinary Euler-partition block containing a part not divisible by a
specified prime. It does not prove a new all-index sign inequality.
The dyadic case reduces that block to a simple difference of two
canonically saturated odd-modulus means. A separate compact author
computation checks the predetermined boundary
\(e_{1024}-e_{512}/2\) exactly and finds it positive.

The preceding frozen packet proved positivity of all \(e_n\) through
512, and all 936 prime complements \(e_{pm}-e_m/p\) with \(m\ge2\),
\(pm\le512\). It refuted positivity of the complete gcd-one block
at 196. The present identities distinguish the surviving single-prime
candidate from that refuted stronger condition. They do not extrapolate
the finite evidence to a universal sign assertion.

## 1. Definitions and immutable dependencies

Use exactly the definitions from the sibling frozen packet
`../canonical-coefficients/CANONICAL_INTERVAL_512.md`, SHA256
`386674a8d4326e13a2ea5f00e9fc280bacd3c8c8c4356539c69447d17a21c9d7`.
In particular,

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\quad
C_1(x)=1-x,\quad H_d(x)=\frac{C_d+C_d^{-1}}2-1,
\quad h_d(k)=[x^k]H_d,
\]

\[
\Pi_n=\prod_{q\le n}q,\quad M_n=n\Pi_n,\quad
D_n=\prod_{q\le n}(1+1/q),\quad
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{h_d(n)}d\quad(n\ge2).
\]

Set \(e_1=0\), the same normalized extension as before. The source
snapshots fixing the canonical normalization and ordinary Euler-partition
scaling are in that frozen packet:

- `inputs/DEGREE_COMPLETE_UV_BALANCE.md`, SHA256
  `f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727`;
- `inputs/CATALOGUE_PRIMITIVE_REDUCTION.md`, SHA256
  `47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556`.

The immutable repository commits and Git blob identifiers are given in
the sibling note and JSON. The latter source proves that scaling every
part of an ordinary Euler partition by \(g\) divides its canonical
normalized contribution by \(g\). Consequently the block with every
part divisible by \(p\) has contribution \(e_m/p\) at degree
\(pm\). Define its complement by

\[
B_{p,m}=e_{pm}-e_m/p.
\tag{1}
\]

This is precisely the complete ordinary Euler-partition block containing
at least one part not divisible by \(p\). It is not a logarithmic
partition block or an arbitrary-modulus remainder.

## 2. Complete cancellation of the higher powers of a prime

**Transfer identity.** Let \(p\) be any prime, let \(m\ge1\) be
an integer, put \(n=pm\), \(t=v_p(n)\ge1\), and

\[
N=M_n/p^{t+1}.
\]

Then \(p\nmid N\), and

\[
\boxed{
B_{p,m}=\frac1{pD_n}\sum_{r\mid N}
\frac{p h_r(n)+h_{pr}(n)-h_r(m)}r.
}
\tag{2}
\]

Every other prime and every other canonical prime exponent remains in
\(N\). In generating-function notation the numerator is the
degree-\(n\) coefficient of
\(pH_r(x)+H_{pr}(x)-H_r(x^p)\).

**Proof.** For \(p\nmid r\) and \(j\ge1\), the exact Euler
product identity is

\[
C_{p^jr}(x)=C_{pr}(x^{p^{j-1}}).
\tag{3}
\]

Thus the degree-\(n\) sum in \(e_n\), decomposed according to the
power of \(p\) in its divisor, is

\[
e_n=\frac1{D_n}\sum_{r\mid N}\frac1r
\left(h_r(n)+\sum_{j=1}^{t+1}
\frac{h_{pr}(n/p^{j-1})}{p^j}\right).
\tag{4}
\]

The expression \(h_d(k)\) is zero when the displayed lower degree
is not an integer. Here every relevant lower degree in (4) is integral.

To express the smaller coefficient with the same cutoff, extend its
modulus from \(M_m\) to

\[
m\Pi_n=M_n/p=p^tN.
\]

The only newly adjoined primes exceed \(m\), each with exponent
one. For such a prime \(q\), adjoining \(q\) to a divisor swaps
\(C_d\) and its inverse through degree \(m\), so it preserves
the symmetric coefficient and multiplies its unnormalized divisor mean
by \(1+1/q\). This is exactly the change in the normalizer.
The extension therefore leaves \(e_m\) unchanged, including when
\(p>m\). It follows that

\[
\frac{e_m}p=\frac1{D_n}\sum_{r\mid N}\frac1r
\left(\frac{h_r(m)}p+
\sum_{j=1}^{t}\frac{h_{pr}(m/p^{j-1})}{p^{j+1}}\right).
\tag{5}
\]

Since \(n=pm\), every term with \(j\ge2\) in (4) cancels
exactly with one term in the sum in (5). The three remaining terms
are (2). At \(m=1\), all linear symmetric coefficients vanish,
so the same calculation agrees with \(e_1=0\). This proves the
identity for every stated prime and integer. ∎

This proof uses the exact canonical cutoff in a material way: the
normalizer cancellation between \(M_m\) and \(m\Pi_n\) would
not follow for an arbitrary unrelated pair of moduli.

## 3. The dyadic identity

Define the saturated odd part of the canonical modulus by

\[
\Pi_n^{\mathrm{odd}}=\prod_{3\le q\le n}q,
\qquad M_n^{\mathrm{odd}}=\operatorname{oddpart}(n)\Pi_n^{\mathrm{odd}},
\qquad D_n^{\mathrm{odd}}=\prod_{3\le q\le n}(1+1/q),
\]

and its normalized coefficient by

\[
O_n=\frac1{D_n^{\mathrm{odd}}}
\sum_{r\mid M_n^{\mathrm{odd}}}\frac{h_r(n)}r,
\qquad O_1=0.
\tag{6}
\]

No odd prime is omitted. Every odd prime dividing \(n\) retains
exponent \(v_q(n)+1\); every other odd prime up to \(n\)
retains exponent one.

**Dyadic reduction.** For every integer \(m\ge1\),

\[
\boxed{B_{2,m}=O_{2m}-\frac{O_m}{3},\qquad
e_{2m}=\frac{e_m}{2}+O_{2m}-\frac{O_m}{3}.}
\tag{7}
\]

For every odd \(u\ge1\), one also has \(e_u=O_u/3\).

**Proof.** For odd \(r\), including \(r=1\) under the prescribed
normalization,

\[
C_{2r}(x)=C_r(-x),\qquad h_{2r}(k)=(-1)^k h_r(k).
\]

At even degree \(n=2m\), formula (2) therefore becomes

\[
B_{2,m}=\frac1{2D_{2m}}
\sum_{r\mid M_{2m}^{\mathrm{odd}}}
\frac{3h_r(2m)-h_r(m)}r.
\tag{8}
\]

Now \(D_{2m}=\tfrac32D_{2m}^{\mathrm{odd}}\), and
\(\operatorname{oddpart}(2m)=\operatorname{oddpart}(m)\).
Stabilizing the degree-\(m\) mean across the extra odd primes from
\(m\) to \(2m\) changes its numerator by exactly the change in
\(D^{\mathrm{odd}}\). Hence the two sums in (8) normalize to
\(O_{2m}\) and \(O_m\), respectively, giving (7).

For odd \(u\ge3\), the exponent of 2 in \(M_u\) is one.
The two divisors \(r,2r\) contribute
\((1-1/2)h_r(u)/r\); division by
\(D_u=\tfrac32D_u^{\mathrm{odd}}\) gives \(e_u=O_u/3\).
The case \(u=1\) follows from the zero linear coefficient. ∎

Thus the proposed universal dyadic complement inequality is exactly
\(O_{2m}\ge O_m/3\) for these canonical odd means. Positivity
of unrelated fixed odd-modulus families does not establish it.

For completeness, repeated use of (7), with \(n=2^t u\),
\(u\) odd and \(t\ge1\), gives the exact closed form

\[
e_{2^t u}=O_{2^t u}
+\frac13\sum_{j=1}^{t-1}2^{-j}O_{2^{t-j}u}
-\frac1{3\,2^t}O_u.
\tag{9}
\]

The negative last term is retained. Omitting it would change the
canonical target.

## 4. Relation to the refuted primitive candidate

The primitive transform in the frozen source is

\[
ne_n=\sum_{d\mid n}d a_d.
\]

Subtracting the same identity at \(m=n/p\) proves

\[
\boxed{
nB_{p,m}=\sum_{\substack{d\mid n\\v_p(d)=v_p(n)}}d a_d.
}
\tag{10}
\]

Equivalently, for \(n=p^t u\) with \(p\nmid u\),

\[
B_{p,n/p}=\frac1u\sum_{s\mid u}s a_{p^t s}.
\tag{11}
\]

A negative individual primitive coefficient can be compensated by other
terms of (11). At prime powers there are no other terms:
\(B_{p,p^{t-1}}=a_{p^t}\). In particular the targeted next dyadic
comparison below is exactly \(a_{1024}\). The known negative
\(a_{196}\) does not by itself refute (1), as the earlier full
certificate explicitly verifies both prime complements at 196.

## 5. A local sign argument already fails

Neither (2) nor (8) is a sum of nonnegative individual divisor terms.
A small exact example occurs for \(p=2\), \(m=2\), \(r=3\).
Since

\[
C_3=1+x+x^2,\qquad C_3^{-1}=\frac{1-x}{1-x^3},
\]

one has \(h_3(4)=-1/2\) and \(h_3(2)=1/2\), giving

\[
3h_3(4)-h_3(2)=-2.
\tag{12}
\]

The complete canonical transfer at degree 4 also includes \(r=1\),
whose corresponding numerator is 1. As \(D_4=2\),

\[
B_{2,2}=\frac1{2D_4}\left(1-\frac23\right)=\frac1{12}>0.
\]

This excludes a proof that assigns a nonnegative sign to every
individual transfer kernel. A successful argument needs compensation
across divisors or a different representation of their complete mean.
The example is internal to the actual degree-4 canonical modulus.

## 6. The predetermined boundary at degree 1024

`targeted_dyadic.py` imports the frozen author evaluator, whose SHA256
is `af6fd4c2b02d8bc33b9ceca183d674038d51c646d7ef303124e9e0c38912cb57`.
It performs one exact cutoff-32 computation at degree 1024, with 2048
small cores and all 172 primes up to 1024. It compares all 511 earlier
canonical values with the frozen JSON, SHA256
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`.
All agree.

The compact output `DYADIC_1024_AUTHOR_PROBE.json` preserves the exact
rationals \(e_{1024}\), its squarefree part, its full prime-power
correction, \(e_{512}\), and \(B_{2,512}\). It also preserves the
complete prime list and digests of the core, joint, scale, and complete
coefficient arrays. The arrays used internally to obtain the requested
boundary are not published as a new interval certificate.

The resulting exact inequalities are

\[
\boxed{\frac2{25}<e_{1024}<\frac1{12},\qquad
B_{2,512}=a_{1024}>\frac1{54}>0.}
\tag{13}
\]

For readability only, the values are approximately
\(e_{1024}=0.08137734631223131\) and
\(B_{2,512}=0.018826976581603823\); the JSON contains the exact
fractions on which (13) is based. Its positive power correction is
approximately \(0.031439768574023565\), and the squarefree part is
approximately \(0.04993757773820774\).

This is an author boundary check using the same frozen evaluator, not
an independent implementation or a Lean result. Its observed runtime is
optional diagnostic metadata and not a premise. Any later independent
review must have a separate receipt identifying these precise files.
The universal sign of (1), or equivalently the dyadic comparison in
(7), remains unresolved here.
