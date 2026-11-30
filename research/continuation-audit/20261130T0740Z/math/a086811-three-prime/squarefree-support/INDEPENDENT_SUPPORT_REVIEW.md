# Independent review of the squarefree support identities

PASS for the support inversion, the two neighboring support-cube
identities, and the stated exact obstructions. These are ordinary
mathematical results about parts of the prime-index formula. Neither
an individual positive cube nor their union supplies a lower bound
on the full coefficient without a sign bound on its complement.

## Why support inversion holds

For squarefree odd d, expand C_d and its inverse in their Euler
products over divisors of d. Every partition appearing has lcm L
dividing d. Writing d=Lr with gcd(L,r)=1 multiplies every Euler
exponent for the used parts by mu(r). The sum of the positive and
negative exponent products is invariant under that simultaneous
sign change. Its integral contribution therefore depends on L,
not on the unused factors r. Grouping the coefficient of degree q
by exact lcm gives A_d(q)=sum over L dividing d of K_L(q).
Möbius inversion yields the displayed K formula.

At odd prime q, any contributing partition has gcd one; every part
is odd and squarefree in this expansion. Partitions with all parts
distinct have odd cardinality and paired Euler contribution zero.
Consequently these K values are the actual signed support counts
in Theorem 5, with weights K_L(q)/(6D(L)). This preserves the
normalization already independently reviewed in the sibling packets.

## Singleton obstruction

If p<q are odd primes, C_p has degree p-1 and
1/C_p=(1-x)/(1-x^p). Thus A_p(q)=-1 when p divides q-1 and is zero
otherwise. Since A_1(q)=1 for q>=3, K_p(q)=A_p(q)-A_1(q) equals
-1 minus that indicator. Every such support is negative. The
smallest possible case is q=5,p=3. The exact finite prefix checks
through prime 19 also show that adding all singleton supports to
the empty support first gives a negative result at q=19.

## Neighboring support cubes

Let P be an odd squarefree divisor of q-1 or q+1. In either case
P<q because the neighboring number is even. For each d>1 dividing
P, the polynomial coefficient of C_d at degree q vanishes. The
polynomial J_d=(1-x^d)/C_d has degree d-phi(d), and
1/C_d=J_d/(1-x^d). Its inverse coefficients therefore repeat with
period d. The degree is at most d-2 for odd d>1.

For P dividing q-1 the relevant residue is one, where the inverse
coefficient is mu(d); this also agrees with A_1(q)=mu(1)=1. Hence
K_L(q)=sum over d dividing L of mu(L/d)mu(d)=(-2)^omega(L).
Summing over all L dividing P and expanding the finite product gives

    (1/6) product over p dividing P of (p-1)/(p+1).

For P dividing q+1 the relevant residue is d-1, outside the degree
of J_d, so A_d(q)=0 for d>1, while A_1(q)=1. Inversion now gives
K_L(q)=mu(L), and the full support cube has weight

    (1/6) product over p dividing P of p/(p+1).

Both products are positive, at every finite support rank. Odd
divisors of q-1 and q+1 are coprime, so these two support cubes
intersect exactly at L=1. Their union subtracts its weight 1/6
once. The author explicitly records negative omitted remainders at
q=7 and q=37. Those examples prevent treating the positive partial
contribution as a lower bound for e_q.

## The even-support obstruction

At q=59 and L=1155, the independently recomputed integer count is
K=-2 although mu(L)=+1. There are 351 partitions with exactly this
lcm: 45 positive, 47 negative and 259 zero contributions. Thus a
general claim that the sign of K_L(q) follows mu(L) is false. This
is a specified counterexample, not a claim of minimality for this
parity failure and not a negative canonical coefficient.

## Independent computation and scope

The adjacent checker recomputes every A_d entry of the fixed-support
table with signed Newton recurrences based on Ramanujan sums. This
differs from the author's sequential Euler-factor multiplication.
It separately enumerates multiplicity vectors restricted to the
divisors of 1155 and uses the earlier independent repeated-class
weight routine to obtain all 351 signs. The full q=5 and q=37
groupings, singleton examples, all twelve recorded cubes, and all
six union/remainder records are checked exactly. Large cube cases
use the proved numerator-degree and periodicity identity, not a
new canonical coefficient scan. The frozen previously reviewed
coefficient table supplies the full e_q values in the remainder
comparisons; the contiguous certified interval remains 2 through512.
