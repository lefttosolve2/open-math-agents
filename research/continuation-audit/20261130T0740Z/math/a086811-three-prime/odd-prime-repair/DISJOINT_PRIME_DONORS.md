# A uniform, disjoint repair of the residual-seven fibers

Status: an ordinary mathematical lemma with an exact author certificate.
The construction applies to a specified family of blocks in the actual
prime-index formula. It does not cover every partition, establish the
sign of the entire coefficient, or claim Lean catalogue acceptance.

## Definitions and statement

Use the exact reduced odd-part weights from Gallot–Moree–Hommersom,
[arXiv:0803.2483v1](https://arxiv.org/pdf/0803.2483v1), Theorem 5:

\[
 e_q=\sum_\lambda w_q(\lambda),\qquad
 w_q(\lambda)=\frac{T_\lambda(L(\lambda))}{6D(L(\lambda))},
 \qquad D(L)=\prod_{p\mid L}(p+1).                         \tag{1}
\]

Here q is an odd prime. The sum is over odd-part partitions of q with
squarefree least common multiple and at least one repeated part.
T is the paired integral Euler term defined in the frozen companion
`../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md`. These are the
reduced weights; the literal full ordinary-partition weights are three
times as large. No normalization is changed in this packet.

As in that companion, F replaces each part of Mobius value -1 by that
many ones and preserves each part of Mobius value +1. Fix a prime q>=37,
and put

\[
 N=(q-7)/2,\qquad
 \mathcal J_q=\{j>1:j\mid N,\ j\text{ odd and squarefree},\ \mu(j)=1\}.
\]

For each j in this set, put m=2N/j. Thus m is even and at least 2. Define
the complete fiber

\[
 \mathcal F_j=F^{-1}\big((j^m,1^7)\big).
\]

**Theorem.** All negative fibers among the F_j can be repaired
simultaneously by adjoining three positive, prime-only partitions to
each such fiber. Each donor has exactly the same weight as the absolute
weight of the negative term that it cancels. No donor is used twice,
and no donor belongs to any F_j. The resulting blocks are pairwise
disjoint and have weight 1/(6D(j)). Fibers needing no repair are already
positive, with weight 11/(144D(j)).

The statement includes every eligible j at a fixed q, not only one
chosen j or one sampled prime. In particular, it repairs the previously
negative fiber (15^(2t),1^7) at each prime q=30t+7.

## 1. The five-term fiber and its sign

An eligible j has at least two prime factors and is at least 15. Also,
7 does not divide j: otherwise q=jm+7 would be divisible by 7 and would
exceed 7. Every preimage retains j^m; its remaining negative-Mobius
parts have total at most 7. Consequently the complete fiber has exactly
the five remaining-part patterns

\[
 (1^7),\quad(3,1^4),\quad(5,1^2),\quad(3^2,1),\quad(7).
\]

Since j has Mobius value +1 and is repeated, the five T values are
respectively 1,-1,-1,0,-1. The zero follows because both a positive-
Mobius part and a negative-Mobius part are repeated. For p=3,5,7 put

\[
 \delta_p(j)=\frac{D(j)}{D(\operatorname{lcm}(j,p))}
   =\begin{cases}1,&p\mid j,\\1/(p+1),&p\nmid j.\end{cases}
\]

The total weight of F_j is therefore

\[
 \frac{1-\delta_3(j)-\delta_5(j)-1/8}{6D(j)}.             \tag{2}
\]

If neither 3 nor 5 divides j, this is 11/(144D(j))>0. If at least one
does, it is negative. For each negative fiber we create three requests
(j,p), p in {3,5,7}, requiring a positive donor of support
L=lcm(j,p) and weight 1/(6D(L)). A prime-only partition with precisely
this support and a repeated part has T=1, so it meets the request.

## 2. How many requests can share one support?

Group all requests by L. A squarefree integer's Mobius sign records
the parity of its number of prime factors.

* If L has an even number of prime factors, the added p was already
  in j. Hence L=j and p is 3 or 5. There are at most two requests.
* If L has an odd number of prime factors and 7 divides L, only p=7
  is possible. The other choices would make 7 divide j, which was
  excluded above. There is exactly one request.
* If L has an odd number of prime factors and 7 does not divide L,
  p is 3 or 5. Because the requesting j contains at least one of 3 and
  5, L contains both. There are at most two requests, from L/3 and L/5.

This classification is what prevents a hidden reuse of donors. The
only collision between two different j's is handled by giving the
common support two different prime-only partitions.

## 3. Explicit donors and uniform representation bounds

Let a<b be the two smallest prime factors of a requested support L,
and let R be the sum of its other prime factors. Always a<=5. Put
S=q-R. There is a unique beta in {1,...,a} satisfying

\[
 b\beta\equiv S\pmod a,
 \qquad \alpha=(S-b\beta)/a\in\mathbb Z.
\]

Order the one or two requests at L lexicographically by (j,p). For its
kth request, indexed from k=0, use the partition

\[
 \rho_{L,k}=
 \big(a^{\alpha-kb},\ b^{\beta+ka},\
                  (r^1)_{r\mid L,\ r\ne a,b}\big).       \tag{3}
\]

The superscripts in (3) are multiplicities. Its total degree is q.
If there are h requests, h<=2, it suffices to prove

\[
 S\ge h ab+a.                                           \tag{4}
\]

Indeed beta<=a gives alpha>= (h-1)b+1, so all multiplicities in
(3) are positive. Also S>=ab+a>a+b, so at least one part is repeated.
All parts are primes and hence have Mobius value -1. The paired Euler
term is therefore exactly 1, giving the required weight 1/(6D(L)).

The following bounds prove (4) for unbounded q and unbounded support.
They are not inferred from the finite certificate. We use the elementary
fact that the product of at least two distinct odd primes is at least
their sum; adding another prime preserves that inequality.

**Even support.** Here L=j, so q>=2L+7. Write L=ab d. If d=1 then
R=0. Otherwise the number of primes in d is even and at least two,
so R<=d. In either case

\[
 2L-R\ge2ab.
\]

For d>1 this follows from 2ab(d-1)>=d>=R. Thus
S>=2ab+7>=2ab+a, which handles both possible requests.

**Odd support containing 7.** Here L=7j and h=1. The smallest prime
a belongs to j, and b is no larger than the second smallest prime of
j, so ab<=j. Since the sum of the prime factors of j is at most j,

\[
 R=\sum_{r\mid j}r+7-a-b\le j+7-a-b\le j-1.
\]

Consequently S>=2j+7-(j-1)=j+8>=ab+a, proving (4).

**Odd support not containing 7.** Here L=15d, a=3, b=5, where d>1
has no prime factor 2,3,5,7. Thus d>=11 and R<=d. A requesting j is
L/3 or L/5, so j>=3d and q>=6d+7. It follows that

\[
 S\ge5d+7\ge62>33=2ab+a.
\]

This also handles both possible requests. All three cases of (4) are
therefore established uniformly.

## 4. Disjointness and exact cancellation

Donors for different L have different sets of prime parts. For a fixed
L, the k=0 and k=1 donors have different multiplicities of b. Hence
all donors are distinct. Every donor contains only prime parts;
every original fiber contains a repeated composite positive-Mobius
part j. No donor belongs to an original fiber. The original fibers
are also mutually disjoint because their F-images differ.

Pair each of the three negative rows of F_j with its assigned donor.
Their weights cancel exactly. The zero row remains zero and the
(j^m,1^7) row remains with weight 1/(6D(j))>0. Fibers with no factor
3 or 5 remain positive by (2), without taking any donors. This proves
the theorem and accounts for every use of positive mass.

For example, at q=30t+7 the three negative rows of the j=15 fiber
are canceled by

\[
 (3^{10t-1},5^2),\qquad
 (3^{10t-6},5^5),\qquad
 (3^{10t-5},5^3,7).
\]

These have respective weights 1/144, 1/144, 1/1152. They are all
distinct for every t>=1. The eight-partition block, including the five
original terms, has weight 1/144. These are precisely the donors
specified by formula (3).

At q=337, the eligible j's are 15,33,55. The requests (33,5) and
(55,3) both have support 165. Formula (3) assigns them
(3^107,5,11) and (3^102,5^4,11), respectively. Their equal weights
are spent once each, not counted twice as the same donor.

## 5. The total weight extracted by these blocks

For a finite prime set P define

\[
 \mathcal E(P)=\frac12\left(
       \prod_{r\in P}\left(1+\frac1{r+1}\right)
      +\prod_{r\in P}\left(1-\frac1{r+1}\right)\right).
\]

It is the sum of 1/D(j) over even-cardinality subsets, including the
empty subset j=1. Let P be the odd prime divisors of N, and set
E=E(P), E_0=E(P\{3,5}). The repaired j's have total reciprocal weight
E-E_0; the unrepaired nonempty ones have weight E_0-1. Therefore the
exact total of all the disjoint positive blocks is

\[
 C_q=\frac{E-E_0}{6}+\frac{11(E_0-1)}{144}
     =\frac{24E-13E_0-11}{144}.                         \tag{5}
\]

If no j is eligible, this sum is zero. Otherwise it is positive. In
particular C_q>=1/144 for prime q=30t+7, since j=15 is then eligible.

Equation (5) is the contribution of a specified union of partitions,
not a lower bound for e_q: the sign of the omitted partitions has not
been established. The donors all come from the all-ones F-fiber, but
only their individually proved positive terms are removed from that
fiber; no sign assertion is made about its remainder. Further repairs
must respect this ledger and cannot reuse these donors. This is the
remaining global difficulty for a partition-based positivity proof.

## Certificate, dependency hashes, and finite scope

`disjoint_prime_donors.py` produces
`DISJOINT_PRIME_DONORS_CERTIFICATE.json` using only integer and Fraction
arithmetic. It checks eight deliberately selected prime examples,
covering all support cases and the shared-support collision, with
36 original fibers, 180 original partitions, and 90 distinct donors.
All 30 negative fibers are repaired; 19 support groups require two
distinct donors. Every multiplicity, degree, support, Euler term,
weight, and bound (4) is recorded and checked. These examples include
four- and five-prime support unions. They are not a canonical interval
scan and are not the justification for the uniform quantifiers.

For the five selected primes at most 512, the script also reads the
previously reviewed canonical coefficient. The exact remaining sum
after these blocks is positive in those five examples. In particular,
at q=37 it is 15293/544320. This finite observation is not extended
to any other q. At the three larger example primes, only the stated
blocks are computed; no sign claim about e_q is made.

The exact dependency paths and SHA256 hashes are bound in the JSON.
The obstruction note has SHA256
`7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139`.
The reused coefficient file
`../canonical-coefficients/CANONICAL_INTERVAL_512.json` has SHA256
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`.
No dependency file is changed.

Reproduce from this directory with `python disjoint_prime_donors.py`.
The script deterministically rewrites only its certificate. Independent
review should verify the uniform support classification, bounds (4),
and disjointness argument, in addition to the finite exact examples.
