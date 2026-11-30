# Independent review of the residual-seven donor construction

## Verdict and exact scope

PASS for the ordinary uniform lemma in `DISJOINT_PRIME_DONORS.md`.
For each prime q at least 37, every eligible residual-seven fiber is
handled simultaneously. The negative fibers receive distinct positive
prime-only partitions of exactly matching weight, and the resulting
blocks are disjoint. This proves positivity of those blocks. It does
not prove that the complementary sum is nonnegative, so their total
C_q is not an established lower bound for e_q.

The analytic review below establishes the unbounded quantifiers. The
adjacent independent checker verifies the eight finite certificates
using independently written partition weights and an exhaustive
two-coin solution search. It does not import the author's evaluator.

## Source and normalization

The normalization has already been independently checked against
Gallot–Moree–Hommersom, *Value distribution of cyclotomic polynomial
coefficients*, Theorem 5, in the sibling literature and pairing
reviews. An odd-prime reduced term is T/(6D(L)), where
D(L)=product over p dividing L of (p+1). The corresponding ordinary
partition term is three times this value. All uses below retain the
reduced convention; the argument never treats its selected blocks as
unchanged subsets of the ordinary partition formula.

## Complete fibers and requests

For N=(q-7)/2 and j>1 an odd squarefree divisor of N with mu(j)=1,
j has at least two prime factors and j>=15. Its multiplicity
m=2N/j is even and at least two. Since q is prime and exceeds 7,
7 cannot divide j. Flattening all negative-Mobius parts to ones
leaves only residual degree seven. Thus the five residual patterns
listed by the author are exhaustive, independently of q and j.

The repeated positive-Mobius part j forces the surviving Euler sign.
The five integral paired coefficients are 1,-1,-1,0,-1. The repeated
3 in the fourth pattern has the opposite Mobius class, giving zero.
This yields the author's exact fiber formula. It is positive precisely
when neither 3 nor 5 divides j; otherwise it is negative. Each negative
fiber has three negative rows, indexed by p=3,5,7.

Each requested donor needs exactly the prime support of lcm(j,p).
An all-prime partition with a repeated part has paired coefficient 1:
all prime parts have the same negative Mobius value, so the one
surviving Euler product has all coefficients +1.

## Capacity classification

Fix a requested support L. If its number of prime factors is even,
the requested p was already a factor of j; therefore j=L and only
p=3 or 5 is possible. There are at most two requests, even if both
come from the same fiber.

If L has odd support size and contains 7, necessarily p=7, because
j itself cannot contain 7. There is exactly one possible request.
If L has odd support size and omits 7, p is 3 or 5. Since a negative
fiber's j contains at least one of those primes, L contains both.
The only possible requesting j values are L/3 and L/5. This proves
the two-request limit, including the collision between different
fibers; it is not inferred from the selected examples.

## Uniform two-coin construction

Let a<b be the smallest support primes, let R be the sum of the
remaining support primes, and put S=q-R. Since every requesting j
contains 3 or 5, a<=5. Distinct primality gives gcd(a,b)=1. Therefore
there is exactly one beta in {1,...,a} with b beta congruent to S
modulo a. Put alpha=(S-b beta)/a.

For h requests, the bound S>=hab+a implies
alpha>=(h-1)b+1. Thus the h pairs
(alpha-kb,beta+ka), 0<=k<h, have positive integral entries. Their
weighted sums are S. Adding each other support prime once gives
degree q and precisely the desired support. Since S>=ab+a>a+b,
at least one part repeats. The required bound holds as follows.

* Even support: L=j=ab d and q>=2L+7. If d=1 then R=0. Otherwise
  d has at least two distinct odd prime factors and R<=d. The
  elementary inequality 2ab(d-1)>=d shows 2L-R>=2ab. Consequently
  S>=2ab+7>=2ab+a, sufficient for both possible requests.
* Odd support containing 7: L=7j and h=1. The two smallest support
  primes have product ab<=j. Also R<=j+7-a-b<=j-1. Therefore
  S>=j+8>=ab+a; the last margin is at least three since a<=5.
* Odd support omitting 7: L=15d, a=3, b=5, d>=11 and R<=d. Each
  requesting j is at least 3d, so S>=5d+7>=62>33=2ab+a.

For completeness, the product-versus-sum fact used here follows
from uv>=u+v for distinct odd primes u,v, and is preserved when
another odd prime is multiplied in. The one-prime remaining-support
case has equality between its sum and product. No asymptotic or
finite-search assumption enters these bounds.

## Disjointness and accounting

Different L values give different prime-part supports. At fixed L,
the two donors have distinct multiplicities of b. Every original
fiber contains a repeated composite j, whereas every donor contains
only primes; hence donors and original fibers are disjoint. Original
fibers have different flattening images and are mutually disjoint.

The weight of each donor is exactly the magnitude of its designated
negative row, because both have the same D(L) and paired coefficients
of opposite signs. Cancellation leaves weight 1/(6D(j)) for a
repaired block. The unrepaired fiber has weight 11/(144D(j)).

Expanding the two Euler products defining E(P) directly over subsets
shows that E(P) is the sum of 1/D(j) over even subsets, including
j=1. Removing primes 3 and 5 gives E0. Thus repaired j values have
reciprocal total E-E0, and unrepaired nonempty ones have E0-1.
Their total is exactly (24E-13E0-11)/144. It is positive if an
eligible j exists and zero otherwise. The omitted partition sum has
not been controlled, including the remainder of the all-ones
flattening fiber from which these donors were taken.

## Finite independent verification

`independent_donor_review.py` checks source hashes and every stored
fiber, support request, donor, multiplicity, degree, weight, distinctness
claim, threshold and closed total in the eight selected examples. It
enumerates all positive two-coin representations for each support to
verify capacity independently of the author's modular constructor.
It imports only the earlier independently written, hash-bound
repeated-Mobius-class weight implementation. That earlier code checks
all 760 reduced partitions at 37; the 6,144-divisor enumeration remains
the author's check, with the normalization independently justified by
the closed Euler-product argument in the literature review.

The finite examples are corroboration of this proof. They do not
extend the contiguous canonical coefficient interval beyond 512.
