# Independent review of the prime-tail checkpoint

**PASS for the exact identities and their stated scope.** The checkpoint
does not prove the unrestricted sign conjecture. Its unchanged statement
that it was author-derived records the state before this separate review.

## Analytic review

For an odd prime q, write A_d(n)=[x^n](C_d+C_d^{-1}) and
B_d(n)=mu(d)[x^n](C_d-C_d^{-1}), with C_1=1-x. The already reviewed
prime-partition formula and support inversion give the cube weight

    S(P;q) = (1/(6 Z(P))) sum_{d|P} A_d(q)/d,
    Z(P) = product_{p|P}(1+1/p),

for an odd squarefree P. In particular, the entire prime coefficient is
the cube over the odd primes below q. This is a prime-index formula;
composite coefficients require their additional divisor-scale terms.

For an odd prime p not dividing d, the Euler identity is
C_{dp}(x)=C_d(x^p)/C_d(x). This includes d=1 under the fixed convention.
Suppose q/2<p<q. Since 2p>q,
C_d(x^p)=1-mu(d)x^p modulo x^(q+1). Therefore

    A_{dp}(q) = A_d(q) + B_d(q-p).

For a set R of such large primes, the general Euler product has the
factor C_d(x) or C_d(x)^{-1} according to |R|'s parity, and single-prime
substitutions with the opposite parity. All products of two positive
large-prime degrees exceed q. Expanding the symmetric pair consequently
gives, for either parity,

    A_{d product R}(q) = A_d(q) + sum_{p in R} B_d(q-p).

This establishes the author's equation (12) for every finite R, rather
than inferring it from the one-prime case without checking parity.
Normalized divisor weights select p with probability 1/(p+1).

For k=q-p, k is even and 2<=k<q/2. Pairing the terms indexed by d and
2d in the primary paper's signed-mean formula gives the odd-divisor
expression

    f_k = (1/(6 Z(P_k))) sum_{d|P_k} B_d(k)/d.

Indeed C_{2d}(x)=C_d(-x), so the two coefficient differences agree
at even k; mu(2d)=-mu(d) leaves a factor 1-1/2 in the numerator,
while Z(2P_k)=(3/2)Z(P_k). Together with the formula's original factor
1/2, this is 1/6. An extra prime r>k swaps C_d and its inverse through
degree k and reverses mu(d), leaving B_d(k) invariant. Its normalized
divisor weights thus cancel. The average over P_small in the author's
derivation is exactly this f_k. Consequently, for every odd prime q,

    e_q = G_q + sum_{q/2<p<q} f_{q-p}/(p+1),

with G_q and the empty sums interpreted as in the checkpoint. The q=3
case also follows, with an empty tail. This is a specialization of the
pinned pre-existing U/V mixture factorization, not a new positivity
theorem. No sign assumption on either G_q or the signed means was used.

For the support-period statement, the frozen sixteen-row table has
polynomial contribution zero and reciprocal contribution -2 at degree
59 for L=1155. Every d|1155 has phi(d)<=480. Polynomial coefficients
therefore vanish above 480. The identity

    C_d(x)^{-1} = ((1-x^d)/C_d(x))/(1-x^d)

has a polynomial numerator of degree d-phi(d)<d for d>1. It gives
period d from degree zero. The d=1 reciprocal is constant in every
nonnegative degree and has period one. Each reciprocal contribution
thus repeats in a residue class modulo 1155. It follows that the formal
paired-support count K_1155(n)=-2 whenever n>480 and n=59 mod 1155.
The checkpoint's restriction to odd n is valid (and weaker). This
requires neither the existence of primes in that class nor a claim
about the full composite canonical coefficient.

## Independent finite verification and source boundary

The adjacent checker imports no author implementation. It reconstructs
cyclotomic and reciprocal coefficients by signed Newton recurrences
from Ramanujan sums, using exact integer and rational arithmetic.
It checks the four displayed G/tail/e decompositions at q=5,7,19,37
against the frozen canonical table, all four quoted signed means at
q=37, the complete sixteen-divisor support row table, its separate
polynomial and reciprocal totals, and the period consequence at two
additional odd degrees. These finite checks accompany the analytic
argument; they do not replace its universal quantifiers.

The code binds the checkpoint, source factorization, previous independent
literature/support reviews, and canonical certificate by their SHA256
values. Previously reviewed source formulas are reused with explicit
attribution. There is no new primary-source search, coefficient interval
extension, Lean run, or catalogue acceptance in this review.

The remaining inequality is exactly the checkpoint's equation (13).
Even a proof at every prime would leave the composite-index and formal
acceptance obligations. The negative displayed tails also preclude
treating the large-prime additions as pointwise improvements.
