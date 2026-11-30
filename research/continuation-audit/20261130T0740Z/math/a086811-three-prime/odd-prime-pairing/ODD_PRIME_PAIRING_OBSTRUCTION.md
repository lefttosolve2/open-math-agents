# An exact obstruction to a specified odd-prime partition pairing

Status: an ordinary mathematical lemma and exact author certificate.
This packet does not refute canonical positivity, prove positivity at all
prime indices, or satisfy the Lean catalogue acceptance gate. The author
files are frozen once their hashes have been sent for independent review.

## Source formula and normalization

The primary source is Gallot, Moree and Hommersom, *Value distribution of
cyclotomic polynomial coefficients*, Uniform Distribution Theory 6
(2011), no. 2, 177–206, Theorem 5. The exact author version used to check
the formula is the immutable
[arXiv version 1](https://arxiv.org/pdf/0803.2483v1), Theorem 5 and its
proof, printed pages 18 and 20. The
[published paper](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf)
has the same theorem.

Let q be an odd prime and let e_q be the canonical coefficient, normalized
as zeta(2) times the natural mean of the qth cyclotomic coefficient. Put
L(lambda) = lcm of the parts of lambda. For a partition with multiplicities
m_j, define

\[
 T_\lambda(d)=\prod_{j:m_j>0}[y^{m_j}](1-y)^{\mu(d/j)}
             +\prod_{j:m_j>0}[y^{m_j}](1-y)^{-\mu(d/j)},
\]

where mu(d/j) is zero if j does not divide d. For u in {-1,0,1} and m>=1,
the coefficient [y^m](1-y)^u is 1 if u=-1, is -1 if u=1 and m=1,
and is zero otherwise. Thus the formula is entirely integral before its
final rational weight.

For an odd-part partition of prime q with a repeated part, its gcd is 1.
The source's epsilon_2(lambda) is T_lambda(L)/2 when L is squarefree,
and zero otherwise. Theorem 5 therefore reads

\[
 e_q=\sum_{\substack{\lambda\vdash q;\ \text{odd parts}\\
                         \text{some part repeated};\ L(\lambda)\ \text{squarefree}}}
       w_q(\lambda),\qquad
 w_q(\lambda)=\frac{T_\lambda(L)}{6\prod_{p\mid L}(p+1)}.       \tag{1}
\]

The odd-prime hypothesis is part of (1). The singleton (q) has zero
paired weight, and partitions with all parts distinct have zero paired
weight at odd degree. The factor 6 in (1) includes the factor 1/3
between the source's signed sum and e_q.

These reduced odd-part weights are different from the literal weights
of the same partitions in the full canonical ordinary-partition sum.
In that sum, with C_d(x)=prod_{j|d}(1-x^j)^{mu(d/j)}, C_1=1-x,
M_q=q prod_{p<=q}p, and D_q=prod_{p<=q}(1+1/p), the weight is

\[
 W_q(\lambda)=\frac1{2D_q}\sum_{d\mid M_q}\frac{T_\lambda(d)}d
             =\frac{T_\lambda(L)}{2\prod_{p\mid L}(p+1)}
             =3w_q(\lambda).                                  \tag{2}
\]

For the partitions here, q exceeds every part. Divisors containing q^2
give zero; among squarefree divisors only multiples of L can contribute.
On those multiples, T_lambda(d)=T_lambda(L), because a common sign
change swaps the two products. The remaining prime factors cancel D_q,
proving (2). No change of the reciprocal of Phi_1 is made.

## The candidate pairing and its exact failure

On odd-part partitions with squarefree parts, define F as follows:
replace every part j with mu(j)=-1 by j copies of 1; keep every part
with mu(j)=+1, including 1, unchanged. The candidate assertion is that
every fiber of F has nonnegative total weight in (1). A weighted pairing
which pays each negative term using only positive terms in the same
fiber would require that assertion.

**Lemma.** For every integer t>=1 for which q=30t+7 is prime, the fiber
of beta_t=(15^(2t),1^7) has five elements and total reduced weight -1/128.

**Proof.** Since mu(15)=+1, its 2t copies must be retained in every
preimage. No other positive-Mobius part greater than 1 can occur. The
remaining degree is 7, and the only possible negative-Mobius odd parts
are 3, 5 and 7. The five possible preimages and their exact weights are:

| Remaining parts, in addition to 15^(2t) | L | T_lambda(L) | w_q(lambda) |
| --- | ---: | ---: | ---: |
| 1^7 | 15 | 1 | 1/144 |
| 3,1^4 | 15 | -1 | -1/144 |
| 5,1^2 | 15 | -1 | -1/144 |
| 3^2,1 | 15 | 0 | 0 |
| 7 | 105 | -1 | -1/1152 |

The multiplicity 2t is at least 2. It forces the surviving product in
T, so its value is independent of t. In the fourth row the repeated
3 and repeated 15 have opposite Mobius signs, and both products vanish.
Adding the rows gives

\[
 \frac1{144}-\frac1{144}-\frac1{144}-\frac1{1152}=-\frac1{128}.
\]

All five partitions have a repeated part and odd parts; their total
degree is q, as required. This proves the lemma without a sampling
argument. The prime 37 gives the explicit witness t=1. No assertion
about how many primes lie in this progression is needed. QED.

The positive capacity of this fiber is 1/144=8/1152. Its absolute
negative mass is 17/1152. Consequently no allocation confined to the
fiber can pay all its negative terms, even if positive mass may be
split fractionally among several negative terms. A viable pairing
must cross these fibers or use a different aggregation.

## Exact certificate and scope

`signed_partition_fiber.py` uses Python integer and Fraction arithmetic
and no prior mathematical implementation. It exhausts all 760 odd
partitions of the fixed prime 37, obtains the five-element fiber, and
computes its literal full canonical weights by enumerating all 6,144
divisors of M_37. Every literal weight is three times its reduced
weight, as in (2). It also verifies

\[
 e_{37}=\frac{19073}{544320}>0,\qquad
 e_{37}-\sum_{F(\lambda)=\beta_1}w_{37}(\lambda)
       =\frac{46651}{1088640}>0.
\]

Thus the original canonical coefficient at the witness remains positive.
Only the explicitly defined fiberwise pairing has been disproved.

The complete 37 calculation agrees with the previously independently
reviewed `canonical-coefficients/CANONICAL_INTERVAL_512.json`, whose
SHA256 is
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`.
The new JSON records exact fiber terms, the complete odd-part total,
the literal divisor count and normalizer, and a digest of all 760
partition weights. The infinite conditional family follows from the
proof above, not from the finite certificate.

Reproduce from this directory with `python signed_partition_fiber.py`.
The script rewrites only `ODD_PRIME_PAIRING_CERTIFICATE.json` with the
same deterministic bytes. There is no Lean or repository acceptance
claim in this packet.
