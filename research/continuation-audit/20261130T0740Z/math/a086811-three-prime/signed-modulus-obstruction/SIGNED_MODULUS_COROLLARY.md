# A fixed-modulus obstruction to uniform signed-kernel bounds

This is a corollary of an existing, independently recomputed Fourier
certificate. It excludes a concrete possible proof strategy for the
prime-tail bound: one cannot prove the canonical signed-kernel bound
by establishing the same inequality for every odd finite modulus.
It supplies no counterexample to the canonical f_n or e_n.

## Exact premise and provenance

Use C_1=1-x and
C_d=prod_{j|d}(1-x^j)^{mu(d/j)}. The fixed odd squarefree modulus is

\[
 M=100280245065
 =3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31.
\]

Let K=37327641992 and zeta=exp(2 pi i K/M). The existing exact proof
certifies gcd(K,M)=1 and

\[
 \frac{26672938146}{10^{12}}
 \le M|C'_M(\zeta)|
 \le\frac{26672938147}{10^{12}}<\frac1{30}.               \tag{1}
\]

The preserved primary repository proof is
`../canonical-cutoff/inputs/FINITE_MODULUS_OBSTRUCTION.md`, SHA256
`823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521`.
It is an exact copy of
[the pinned w10 Fourier proof](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md),
Git blob `c122a7dc9869613d92bfe1e3cecd7e3921570271`.

The root reviewer independently recomputed all 1,023 sine factors
and (1). Its receipt is `../canonical-cutoff/INDEPENDENT_REVIEW.json`,
SHA256 `28955e0c1486342bd7710b48307b480569fc0a7702d7e073232e0c4bc0323483`;
its independent implementation has SHA256
`d467564482b4a4019d61030551c568dd84318d5394d70f365085b701fa37a084`.
The present short checker binds those files and replays the rational
consequences; it does not purport to recompute the sine certificate.

## 1. Transfer of the Fourier obstruction to signed coefficients

Introduce the signed inverse polynomial

\[
 A_M^{\mu}(x)=(1-x^M)\sum_{d\mid M}\frac{\mu(d)}{dC_d(x)}
             =\sum_{r=0}^{M-1}t_r x^r.                  \tag{2}
\]

Each (1-x^M)/C_d is a polynomial of degree less than M, so the last
sum has exactly M available coefficient positions, with zeros allowed.
At x=1 only d=1 contributes, giving

\[
 \sum_r t_r=A_M^\mu(1)=M.                               \tag{3}
\]

At a primitive Mth root zeta, all proper-divisor terms vanish. The
d=M term, after cancelling its simple root, gives

\[
 A_M^\mu(\zeta)=-\frac{\mu(M)\zeta^{M-1}}{C'_M(\zeta)},
 \qquad |A_M^\mu(\zeta)|>30M.                           \tag{4}
\]

The extra Mobius sign therefore leaves the Fourier magnitude from
the original certificate unchanged. By the triangle inequality,
sum_r |t_r|>30M. Let B_+=sum_{t_r>0}t_r and
B_-=-sum_{t_r<0}t_r. Equations (3) and (4) imply

\[
 B_+-B_-=M,\quad B_++B_->30M,
 \quad B_+>\frac{31M}{2},\quad B_->\frac{29M}{2}.
\]

There are at most M coefficients. Hence some residue r_+ has
t_{r_+}>31/2, and some residue r_- has t_{r_-}<-29/2.

The residues 0 and 1 cannot be either witness. Indeed

\[
 t_0=\prod_{p\mid M}(1-1/p)\in(0,1),\qquad
 t_1=\sum_{d\mid M}\frac1d
     =Z(M)=\frac{2548039680}{955049953}<3.
\]

Thus both witness residues lie between 2 and M-1. No particular
witness residue is identified or claimed to have been computed.

## 2. Consequences for the even signed kernel

For a fixed odd squarefree modulus define, at even n>=2,

\[
 \mathcal F_M(n)=\frac1{6Z(M)}\sum_{d\mid M}
 \frac{\mu(d)([x^n]C_d-[x^n]C_d^{-1})}{d},
 \qquad Z(M)=\prod_{p\mid M}(1+1/p).                     \tag{5}
\]

This equals the canonical signed mean f_n only when the required
complete odd-prime cutoff is present. Here M is fixed instead.

The inverse sum in (2) is periodic with period M. For n>M, every
polynomial C_d term in (5) has vanished, so for n congruent to r mod M,

\[
 \mathcal F_M(n)=-\frac{t_r}{6Z(M)}.                     \tag{6}
\]

Because M is odd, exactly one of M+r and 2M+r is even. It lies in
(M,3M) for each witness residue. Applying this to both residues above
proves the following two simultaneous existential statements:

\[
 \boxed{\begin{aligned}
 &\text{some even }n_-\in(M,3M)\text{ satisfies}
 &&\mathcal F_M(n_-)<
   -\frac{31}{12Z(M)}=-\frac{29606548543}{30576476160},\\
 &\text{some even }n_+\in(M,3M)\text{ satisfies}
 &&\mathcal F_M(n_+)>
   \frac{29}{12Z(M)}=\frac{27696448637}{30576476160}.
 \end{aligned}}                                           \tag{7}
\]

The two magnitudes exceed 9/10. In particular, both proposed universal
fixed-modulus bounds -1/6<=F_M(n) and F_M(n)<=0 are false. This proof
requires no coefficient scan, no prime in a progression, and no
uncomputed degree presented as an explicit counterexample.

## 3. The indispensable cutoff distinction

Every degree in (7) is greater than M, but the fixed modulus still
contains only the ten odd primes through 31. It omits 37 and many
other primes smaller than the degree. The canonical formula for f_n
uses every odd prime at most n, with its prescribed probability.
Thus M is not that canonical modulus at either witness index.

This matters in both directions. The positive value in (7) does not
refute the primary paper's conjecture f_n<0, and the negative value
does not refute a possible canonical lower bound f_n>=-1/6. It does
show that neither bound can be established by first proving it for
arbitrary finite prime supports. Any successful argument for the
canonical tail must use the complete cutoff or an adequate aggregate
inequality. The separately frozen two-target packet concerns actual
canonical f_106 and f_466 and refutes a different, pointwise comparison
with e_n and h_n.

Reproduce the exact bindings and rational implications with
`python check_signed_modulus_corollary.py`. Existing author and
independent-review files remain unchanged. This is ordinary exact
mathematics and carries no Lean or catalogue acceptance claim.
