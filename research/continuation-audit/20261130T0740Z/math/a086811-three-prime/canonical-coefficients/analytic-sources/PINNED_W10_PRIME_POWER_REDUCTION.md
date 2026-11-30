# Prime-power reduction and positive finite-modulus families

## Results and scope

Use the constant-one normalization

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad C_1(x)=1-x,
\qquad
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d}
\]

in \(\mathbb Q[[x]]\), for positive integers \(d,M\). Thus
\(C_d=\Phi_d\) for \(d>1\). Define \(s_M(n)=[x^n]S_M\).

This note proves the exact prime-power recurrence, including constants,
and proves

\[
\boxed{\#\{p\text{ prime}:p\mid M\}\le2
\quad\Longrightarrow\quad s_M(n)>0\quad\text{for every }n\ge2.}
\tag{A}
\]

For every positive modulus, \(s_M(0)=\sum_{d\mid M}1/d>0\) and
\(s_M(1)=0\). The latter follows because a constant-one series and its
reciprocal have opposite linear coefficients.

The sufficient condition involving the remainder
\(B_{p,N}=S_{pN}-S_N(x^p)/p\) is useful for these restricted families.
It cannot hold for every prime \(p\nmid N\), by the independently checked
finite-modulus Fourier obstruction. Section 6 gives the exact implication,
without inventing an identified negative remainder coefficient.

These are ordinary mathematical proofs and reproducible exact arithmetic
checks. This packet is not a Lean kernel check. It does not establish
general nonnegativity of the A086811 catalogue expression or make a novelty
claim. The separately checked all-index integrality theorem is unchanged.

## 1. Exact prime-power recurrence

Let \(p\) be prime, \(p\nmid N\), and \(a\ge1\). For every divisor
\(d\mid N\) and integer \(v\ge1\), the Möbius product gives

\[
C_{p^v d}(x)
=\frac{C_d(x^{p^v})}{C_d(x^{p^{v-1}})}
=C_{pd}(x^{p^{v-1}}).
\tag{1}
\]

Indeed, in a divisor \(p^w e\) of \(p^v d\), the exponent
\(\mu(p^{v-w}d/e)\) is zero unless \(w=v\) or \(w=v-1\).
Those two surviving exponents are respectively \(\mu(d/e)\) and
\(-\mu(d/e)\). All denominators have constant coefficient one, so these
are valid formal-series identities, including \(d=1\).

Put \(H(x)=\sum_{d\mid N}(C_{pd}(x)+C_{pd}(x)^{-1})/(2d)\).
Sorting divisors of \(p^aN\) by their exact power of \(p\) gives

\[
S_{p^aN}(x)=S_N(x)+\sum_{v=1}^{a}\frac{H(x^{p^{v-1}})}{p^v}.
\tag{2}
\]

Separate its first term and reindex the rest to obtain

\[
\boxed{
S_{p^aN}(x)=S_{pN}(x)
+\frac{S_{p^{a-1}N}(x^p)-S_N(x^p)}p.}
\tag{3}
\]

For \(a=1\), the second summand is zero. Thus the proposed identity for
\(a\ge2\) is exact without a constant correction. In particular, its
constant term is

\[
\sigma_{-1}(N)\sum_{v=0}^{a}p^{-v},
\qquad \sigma_{-1}(N)=\sum_{d\mid N}\frac1d.
\]

Define \(B_{p,N}(x)=S_{pN}(x)-S_N(x^p)/p\) and
\(b_{p,N}(n)=[x^n]B_{p,N}\). Then (3) iterates to

\[
\boxed{
S_{p^aN}(x)=\sum_{i=0}^{a-1}\frac{B_{p,N}(x^{p^i})}{p^i}
+\frac{S_N(x^{p^a})}{p^a}.}
\tag{4}
\]

Here \(B_{p,N}(0)=\sigma_{-1}(N)\) and \(b_{p,N}(1)=0\).
Consequently, nonnegativity in positive degrees of both \(S_N\) and
\(B_{p,N}\) implies the same property for every \(S_{p^aN}\).
If \(b_{p,N}(n)>0\) for every \(n\ge2\), (4) also gives strict
positivity for \(S_{p^aN}\) in those degrees.

For \(n\ge1\), set \(t=v_p(n)\). Taking coefficients in (4) gives

\[
s_{p^aN}(n)=
\sum_{i=0}^{\min(a-1,t)}\frac{b_{p,N}(n/p^i)}{p^i}
+\mathbf1_{p^a\mid n}\frac{s_N(n/p^a)}{p^a}.
\tag{5}
\]

In particular, these coefficients stabilize as soon as \(a>t\).
This is an exact reduction of exponents, not a sign assertion.

## 2. Prime powers: positivity and uniform bounds

The starting series is

\[
S_1(x)=\frac{(1-x)+(1-x)^{-1}}2
=1+\frac12\sum_{n\ge2}x^n.
\tag{6}
\]

For a prime \(p\), \(C_p=1+x+\cdots+x^{p-1}\) and
\(C_p^{-1}=(1-x)/(1-x^p)\). Direct substitution yields

\[
B_{p,1}(x)=S_1(x)+\frac1{2p}
\left(\sum_{r=1}^{p}x^r-\frac{x}{1-x^p}\right).
\tag{7}
\]

Thus its constant coefficient is one, its linear coefficient is zero,
and, for \(n\ge2\),

\[
b_{p,1}(n)=\frac12+
\frac{\mathbf1_{n\le p}-\mathbf1_{n\equiv1\pmod p}}{2p}
\ge\frac{p-1}{2p}>0.
\tag{8}
\]

Equation (4) already proves positivity for every prime-power modulus.
The following more precise bounds are useful for adding a second prime:

\[
\boxed{
\frac{p-1}{2p}\le s_{p^a}(n)\le\frac{p}{2(p-1)}
\quad(a\ge0,\ n\ge2).}
\tag{9}
\]

To prove them, first take \(a\ge1\), write \(n=p^t u\), \(p\nmid u\),
and use (2) with \(N=1\). For each \(1\le v\le\min(a,t)\), the
reciprocal of \(C_p(x^{p^{v-1}})\) contributes \(1/(2p^v)\),
while its polynomial contributes zero. If \(t<a\), the only additional
possible contribution is at \(v=t+1\). Therefore

\[
s_{p^a}(n)=\frac12+
\sum_{v=1}^{\min(a,t)}\frac1{2p^v}
+\mathbf1_{t<a}
\frac{\mathbf1_{u<p}-\mathbf1_{u\equiv1\pmod p}}{2p^{t+1}}.
\tag{10}
\]

There is at most one negative term, of magnitude at most \(1/(2p)\).
For the upper bound, replace the final indicator difference by one and
bound all positive terms by the geometric series
\(\frac12\sum_{v\ge0}p^{-v}=p/(2(p-1))\).
For \(a=0\), (9) follows directly from (6).

## 3. Every modulus with just one distinct odd prime

For odd \(d\), the normalization satisfies

\[
C_{2d}(x)=C_d(-x).
\tag{11}
\]

This includes \(d=1\). It also follows directly from the divisor
product: since every divisor \(e\mid d\) is odd,
\((1-x^{2e})/(1-x^e)=1+x^e=1-(-x)^e\).
For odd \(N\), sorting the divisors of \(2N\) therefore gives

\[
S_{2N}(x)=S_N(x)+\frac12S_N(-x).
\tag{12}
\]

Thus \(S_{2N}\) and \(S_N\) have the same coefficient signs:
the multipliers are \(1/2\) in odd degrees and \(3/2\) in even
degrees. For the prime-power remainder,

\[
b_{2,N}(n)=\frac{s_N(n)}2\quad(n\text{ odd}),\qquad
b_{2,N}(2k)=\frac{3s_N(2k)-s_N(k)}2.
\tag{13}
\]

Take \(N=q^b\), where \(q\ge3\) is prime and \(b\ge1\), and put
\(c=(q-1)/(2q)\), \(C=q/(2(q-1))\). By (9),
\(c\le s_N(n)\le C\) for \(n\ge2\), while \(s_N(1)=0\).
Equation (13) is positive in odd degrees at least three. At degree two
it is \(3s_N(2)/2>0\). For \(k\ge2\), it is at least

\[
\frac{3c-C}{2}
=\frac{2q^2-6q+3}{4q(q-1)}>0,
\tag{14}
\]

because \(2q^2-6q+3=2q(q-3)+3>0\). Equation (4) now proves

\[
s_{2^a q^b}(n)>0\quad\text{for every }n\ge2,
\tag{15}
\]

for all \(a,b\ge0\). Cases with either exponent zero follow from
section 2, including \(M=1\). This proof is uniform in both exponents.

## 4. Two distinct odd primes

Let \(p<q\) be distinct odd primes. The binary cyclotomic polynomial is

\[
C_{pq}(x)=\frac{(1-x)(1-x^{pq})}{(1-x^p)(1-x^q)}.
\tag{16}
\]

For \(0\le t<pq\), let \(r(t)\) count pairs of nonnegative integers
\((i,j)\) with \(ip+jq=t\), and put \(r(-1)=0\). There is at most
one such pair: two different pairs have differences
\(i-i'=kq\), \(j'-j=kp\), and a nonzero \(k\) would force one
representation to have value at least \(pq\). Consequently

\[
[x^t]C_{pq}=r(t)-r(t-1)\in\{-1,0,1\}\quad(0\le t<pq).
\]

Since \(\deg C_{pq}=(p-1)(q-1)<pq\), all its coefficients are in
\(\{-1,0,1\}\). Its reciprocal is also flat:

\[
C_{pq}(x)^{-1}
=\frac{(1+x+\cdots+x^{p-1})(1-x^q)}{1-x^{pq}}.
\tag{17}
\]

The numerator has disjoint blocks of \(+1\) in degrees \(0,\ldots,p-1\)
and \(-1\) in degrees \(q,\ldots,q+p-1\). Its degree is less than
\(pq\), so repeating that block with period \(pq\) gives only
coefficients in \(\{-1,0,1\}\).

For \(u,v\ge1\), the same Möbius calculation as in (1) gives

\[
C_{p^u q^v}(x)=C_{pq}(x^{p^{u-1}q^{v-1}}).
\tag{18}
\]

Both this polynomial and its reciprocal are therefore flat. In every
degree, the coefficient of their half-sum is at least \(-1\).

Now let \(a,b\ge1\), \(n\ge2\), and sort the divisors of
\(p^a q^b\) into \(1\), pure powers of \(p\), pure powers of \(q\),
and mixed divisors. The first group contributes \(1/2\). By (9), the
total pure-power contributions are at least \(-1/(2p)\) and
\(-1/(2q)\), respectively. The mixed contribution is at least

\[
-\sum_{u=1}^a\sum_{v=1}^b\frac1{p^u q^v}
\ge-\frac1{(p-1)(q-1)}.
\]

It follows that

\[
\boxed{
s_{p^a q^b}(n)\ge\frac12-\frac1{2p}-\frac1{2q}
-\frac1{(p-1)(q-1)}\ge\frac{13}{120}>0.}
\tag{19}
\]

The last inequality uses \(p\ge3\), \(q\ge5\); each subtracted
term is largest at \((p,q)=(3,5)\). Together with sections 2 and 3,
this proves (A) for every modulus with at most two distinct prime factors.
No assertion about three-prime cyclotomic flatness is used or implied.

## 5. Exact fixed-pair certificates

The accompanying computations concern fifteen specified pairs only.
They were selected from prime bases, small mixed-prime moduli, and the
modulus 105 that defeats a separate unweighted simplification. No
additional search was used to obtain the family proofs above.

For a fixed pair, put \(M=pN\) and \(T_M=2MS_M\). Its coefficients
are integers directly from the Möbius product. Exactly,

\[
2M B_{p,N}(x)=T_M(x)-T_N(x^p).
\tag{20}
\]

`exact_prime_power_check.py` computes these integers by multiplication
by \(1-x^j\) or its geometric reciprocal. It uses no floating point.
The saved arrays include every degree from zero through \(2M\).

Checking this range suffices for **all** positive degrees at the specified
pair. To see this, put
\(P_M=\sum_{d\mid M}C_d/d\) and
\(R_M=\sum_{d\mid M}1/(dC_d)\). For \(M\ge2\), \(\deg P_M<M\).
Also \((1-x^d)/C_d\) is a polynomial of degree less than \(d\),
so \(1/C_d\) has coefficients periodic with period \(d\), starting
at degree zero. Hence \(R_M\) has period \(M\), and \(R_N(x^p)\)
has period \(pN=M\), including \(N=1\).

The polynomial part of \(B_{p,N}\) has degree at most \(M\): only
\(P_1(x^p)=1-x^p\) can reach degree \(M\). After degree \(M\),
the remaining coefficients are periodic with period \(M\). Degrees
\(M+1,\ldots,2M\) cover every tail residue, so degrees
\(1,\ldots,2M\) contain the entire initial part and a complete tail
period. Thus the reported strict positive minima in degrees
\(2,\ldots,2M\) prove strict positivity in every degree at least two
for these fixed pairs. All linear coefficients are zero.

| \(p\) | \(N\) | Minimum in degrees \(2\) through \(2pN\) | First degree attaining it |
|---:|---:|---:|---:|
| 2 | 1 | 1/4 | 3 |
| 3 | 1 | 1/3 | 4 |
| 5 | 1 | 2/5 | 6 |
| 2 | 3 | 1/6 | 4 |
| 3 | 2 | 1/6 | 7 |
| 2 | 15 | 2/15 | 7 |
| 3 | 10 | 2/15 | 7 |
| 5 | 6 | 2/15 | 7 |
| 2 | 105 | 19/210 | 106 |
| 3 | 70 | 4/35 | 211 |
| 5 | 42 | 4/35 | 211 |
| 7 | 30 | 4/35 | 211 |
| 3 | 35 | 8/35 | 106 |
| 5 | 21 | 8/35 | 106 |
| 7 | 15 | 8/35 | 106 |

Run the following to recompute precisely the saved cases and verify their
constant terms, zero linear terms, and positive higher coefficients:

```sh
PYTHONDONTWRITEBYTECODE=1 python verify_saved_certificates.py
```

The output is `CERTIFICATE_REPRODUCTION.json`. The all-degree extension
uses the proof above; the arithmetic script alone is not a kernel proof.

## 6. Why the universal remainder condition cannot survive the obstruction

The separate report `FINITE_MODULUS_OBSTRUCTION.md` and its exact
integer certificate concern

\[
M_*=100280245065=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19
\cdot23\cdot29\cdot31.
\]

Their result is existential: there is an integer \(n\) with
\(M_*+2\le n\le2M_*-1\) and \(s_{M_*}(n)<-29/4\).
They do not identify that integer. The certificate proves, for the
specified primitive root, a rational enclosure of
\(M_*|C'_{M_*}(\zeta)|\) strictly below \(1/30\), from which that
negative coefficient follows by the triangle inequality. The packet's
exact identities are recorded below; its numerical certificate is not
reproduced by the prime-power scripts.

Here is the precise implication for the proposed sufficient condition.
Let \(p_1,\ldots,p_{10}\) be the listed primes in order,
\(N_0=1\), \(N_i=p_1\cdots p_i\), and \(Q_i=M_*/N_i\).
Iterating the defining identity
\(S_{pN}=B_{p,N}+S_N(x^p)/p\) gives

\[
S_{M_*}(x)=\sum_{i=1}^{10}\frac{B_{p_i,N_{i-1}}(x^{Q_i})}{Q_i}
+\frac{S_1(x^{M_*})}{M_*}.
\tag{21}
\]

At a degree \(M_*<n<2M_*\), the last summand contributes zero.
If the left coefficient is negative, at least one summand must have
\(Q_i\mid n\) and

\[
b_{p_i,N_{i-1}}(n/Q_i)<0,
\qquad N_i<n/Q_i<2N_i.
\tag{22}
\]

Section 2 rules out \(i=1\). Thus, by the separately reviewed obstruction,
at least one of the nine specified remaining prefix remainders has a
negative coefficient in its next period. This is an exact existential
consequence. This note does not identify which \(p_i,N_{i-1}\), or
which coefficient degree, realizes it. It does not label the fifteen
positive certificates as evidence for universal positivity.

There is no conflict with (A): \(M_*\) has ten distinct prime factors,
whereas (A) has at most two. The remainder condition is a sufficient
condition, and (A) does not assert it for every two-prime extension.

## 7. Relation to the catalogue and evidence boundaries

For the catalogue degree \(n\ge2\), put
\(M(n)=n\operatorname{primorial}(n)\), and let \(r>n\) be prime.
The already checked normalized coefficient bridge identifies its rational
expression with

\[
M(n)\,[x^n]S_{M(n)}(x).
\tag{23}
\]

The normalization \(C_1=1-x\) causes no error in (23): its coefficient
at degree \(n\ge2\) agrees with that of \(\Phi_1=x-1\).
For every divisor \(d\mid M(n)\), \(r\nmid d\), and the coefficients
of \(\Phi_{dr}\) through the relevant degree agree with those of
\(C_d^{-1}\). The checked coefficient bridge supplies this connection;
the present note does not rerun its proof audit.

The source of that checked all-index integration is
`tharunekam/open-math-agents` commit
`154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`, with the literal formula in
[`AllIndexGuards.lean`](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean).
Its successful native run is
[`46362039687`](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687).
These references concern integrality and statement identity, not a proof
of general sign.

For every prime \(p\mid n\), the exponent of \(p\) in \(M(n)\) is
\(v_p(n)+1\), exactly the coefficient-stabilization threshold in (5).
For a prime \(p\le n\) not dividing \(n\), the exponent is one,
again that threshold. This explains a useful compatibility of the
recurrence with the prescribed modulus; it does not make its remainders
nonnegative.

The positive family (A) covers this particular modulus at \(n=2,3,4\).
For every \(n\ge5\), the primorial already contains \(2,3,5\), so
(A) does not settle the general catalogue case. Likewise, the separate
negative coefficient at \(M_*<n<2M_*\) uses a fixed modulus different
from \(M(n)\): indeed \(M(n)\ge2n>2M_*\). It therefore does not
give a catalogue counterexample.

The cross-referenced ordinary Fourier proof has SHA256
`823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521`.
Its certificate generator has SHA256
`3f7bda53dcc30b38baff589f01e0efbb5138e25df848cbf70e3ec6c1b83b3f27`,
and `FOURIER_CERTIFICATE.json` has SHA256
`cdc5c5158d3dd4b373858c477e44e1efc28853ad6b7899a30ae0fb1835c6ce29`.
The separate `INDEPENDENT_REVIEW.md`, SHA256
`02df53efd8a42fdcd95c1a197b3a6c370f36eea46650894453114a5278152d45`,
confirms the ordinary argument, reproduces the rational enclosure by a
different exact algorithm, and verifies all 1,023 author factor intervals.
Its artifact manifest SHA256 is
`72fe421a8acb26c46fac011cf9074e59dc95db43d58edad71db176f8f8001afc`.
The detailed numerical evidence belongs to that separate packet. No
repository mutation, CI run, catalogue acceptance claim, or modification
of frozen integrality evidence was performed for the present note.
