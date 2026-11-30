# Independent literature and prime-pairing review

**Verdict: PASS for the stated, limited claims.** This review covers the
three frozen literature files and the analytic argument in the frozen
odd-prime pairing packet. It does not assert an all-index sign theorem,
Lean acceptance, or exhaustive knowledge of later literature. The exact
inputs and public references are recorded by the adjacent checker and
`SOURCE_REFERENCES.json`.

## Normalization

Write P_n = product of the primes at most n,
D_n = product of (1 + 1/p), and J_n = product of (p + 1).
With C_d(x) = product over j dividing d of (1 - x^j)^(mu(d/j)),
let H_d = (C_d + C_d^(-1))/2. In particular C_1 = 1 - x.

| Quantity | Exact mapping used in this review |
| --- | --- |
| Natural mean of the nth cyclotomic coefficient | (6/pi^2) e_n |
| Canonical rational coefficient | e_n = D_n^(-1) sum over d dividing n P_n of [x^n] H_d / d |
| Complete squarefree coefficient | h_n = D_n^(-1) sum over d dividing P_n of [x^n] H_d / d |
| Published squarefree notation | g_n = h_n = zeta(2) M(mu(r)^2 a_r(n)) |
| OEIS scaled sequence | n J_n e_n |

The 2011 paper's Theorems 4 and 6 give these mappings; the modified
coefficients in its Definition 1 handle d = 1. Theorem 5 and the mean
normalization give, at an odd prime q,

    e_q = (1/3) sum epsilon_2(lambda) / product_{p | L(lambda)} (p + 1),

over odd-part partitions with a repeated part. Its Lemma 21 identifies
h_q = e_q and the stated odd-prime doubling formula. The preprint page
images resolve formula transcription errors in the indexed published
text. Neither the reciprocal of Phi_1 nor a conditional mean with a
different normalization has been substituted.

## Independent derivation of the weight conversion

The remaining argument is algebra applied to the reviewed definitions.
For a repeated odd-part partition of prime q, its part gcd divides q.
It cannot equal q because that would force the singleton partition (q).
Thus the gcd is 1. A nonzero paired contribution requires squarefree L.
For such a partition let

    T_lambda(d) = product_j [y^m_j](1-y)^(mu(d/j))
                + product_j [y^m_j](1-y)^(-mu(d/j)).

The convention is mu(d/j) = 0 if j does not divide d. The two local
products show epsilon_2 = T_lambda(L)/2, so the reduced weight is

    w_q(lambda) = T_lambda(L) / (6 product_{p | L}(p+1)).

For the literal ordinary-partition contribution, each part is less
than q. Any divisor of q P_q containing q^2 makes every relevant
Mobius value zero. Among squarefree divisors only multiples of L can
contribute. Writing such a divisor as L u, with gcd(L,u) = 1, multiplies
every Mobius value by mu(u); this either leaves the products in place
or swaps them. Therefore T_lambda(Lu) = T_lambda(L). The exact Euler
product cancellation gives

    W_q(lambda)
      = T_lambda(L) / (2 D_q L)
        product_{p <= q, p not dividing L}(1+1/p)
      = T_lambda(L) / (2 product_{p | L}(p+1))
      = 3 w_q(lambda).

Consequently an odd reduced term cannot be combined with an ordinary
partition term without this factor of three. The reduced formula
already incorporates the aggregate contribution from even parts.

## Uniform five-element fiber

The map F replaces every negative-Mobius odd part by that many ones
and retains positive-Mobius parts. It preserves degree. To map to
15^(2t) 1^7, all 2t copies of 15 must be retained, no other positive-Mobius
part greater than 1 may occur, and the remaining degree is exactly 7.
The only eligible negative-Mobius parts within this remainder are 3,
5, and 7. Thus the complete remainder list is

    1^7; 3,1^4; 5,1^2; 3^2,1; 7.

There are exactly five preimages for every t >= 1. The exponent 2t
of 15 is at least two. For a positive exponent m >= 2, the coefficient
of y^m in (1-y) is zero and in (1-y)^(-1) is one. The repeated 15
therefore fixes the surviving sign product independently of t. The
paired values are respectively 1, -1, -1, 0, -1. In the fourth row,
the repeated 3 and repeated 15 force opposite choices, killing both
products. The lcms are 15, 15, 15, 15, and 105. Hence the reduced
weights are

    1/144, -1/144, -1/144, 0, -1/1152,

whose sum is -1/128. The positive capacity is 8/1152 and the negative
demand is 17/1152. This excludes even fractional capacity assignments
confined to the fiber. The literal ordinary contribution is -3/128.
The proof applies whenever q = 30t + 7 is prime; no assertion about
infinitely many such primes is required. The prime 37 supplies one
actual witness.

This review checks the five local terms and the exact Euler-product
conversion without importing the author's implementation. The parent
independently recomputed all 760 reduced odd-partition weights. The
6,144-divisor literal enumeration is the author's check. This review
supplies a separate independent verification of the literal weights by
the closed Euler-product calculation above, without divisor enumeration.
The already reviewed interval input gives e_37 = 19073/544320 > 0,
and the reduced sum outside this fiber is 46651/1088640 > 0.

## Finite corollaries of the previous exact input

The checker reads the frozen 512 JSON and verifies its hash, the final
independent numerical receipt and its evaluator identity. It performs
no coefficient evaluation and imports no author module. It confirms:

- Exactly one row for each n from 2 through 512, with all 97 primes
  through 512 recorded correctly.
- Both e_n and h_n lie strictly above 1/81 and at most 1/2 throughout
  this interval. Each has its unique minimum at 211 and unique maximum
  1/2 at 2; the two minima agree exactly.
- h_q = e_q for all 97 checked primes and the published doubling
  identity for all 53 odd primes q with 2q <= 512.
- e_30 = 45893/241920, h_30 = 70451/241920, and their difference is
  -4093/40320. Squarefree positivity alone does not make this correction
  positive.

The checker also compares these derived facts with every reported field
of `FINITE_SOURCE_MATCH.json`. No interval through 1024 or universal
upper bound is inferred.

## Literature claim boundaries

The 2011 paper labels nonnegativity and the 1/2 upper bound as
Conjecture 1/P5; squarefree positivity is P4. Its integrality remark
is separate. Gong's publisher abstract proves integrality and eventual
divisibility, without furnishing a sign proof. No full-text inspection
of Gong or Moller (1970) is claimed here.

The OEIS indexed entry retains the unproved nonnegativity comment and
an obsolete integrality comment. Direct retrieval returned HTTP 403,
so this review records what the search service indexed, not a separately
verified live edit state. The Maple normalization agrees with n J_n e_n.

Sanna v2, printed page 14, visibly states e_j > 0 for every j >= 1.
The endpoint e_1 = 0 contradicts that literal formulation, and the
paragraph supplies no new sign proof. Removing the endpoint is not a
justification for treating it as a proved all-index result. Finally,
the 2003 preprint's section 8.2, Conjecture 2(2), explicitly identifies
the refuted see-saw inequality. The frozen interval gives
e_34 - e_35 = -18059/4626720, while both coefficients stay positive.

## A concrete remaining prime-index target

A pairing approach now needs a rule that can move capacity between
different F fibers. For negative partitions lambda and positive
partitions nu at the same prime q, one precise target is a nonnegative
rational allocation rho(lambda,nu) satisfying

    sum_nu rho(lambda,nu) >= -w_q(lambda),
    sum_lambda rho(lambda,nu) <= w_q(nu).

The first condition pays each negative term; the second forbids reuse
of positive capacity. A useful construction must specify degree-preserving
splits or merges that change F, verify odd/squarefree admissibility,
and prove these weighted bounds uniformly in q. Restricting all arcs
to a single F fiber fails: this family needs at least 1/128 of net
capacity from outside. Unweighted counts of positive and negative
partitions cannot replace their lcm-dependent capacities.

This is an explicit remaining proof obligation, not a claim that such
a local rule exists. Allowing arbitrary arcs merely reformulates the
desired total inequality; an actual repair must provide structure and
a bound on overlapping demands. The known witness can guide a finite
candidate search, but passing that search cannot establish the uniform
prime theorem. Even a successful prime theorem would leave composite
degrees, their gcd and prime-power terms, and the registered parent
claim to be addressed separately.

## Replay and dependencies

From this directory run `python3 independent_literature_review.py`.
Python's standard library is sufficient. Preserve the adjacent
`odd-prime-pairing`, `canonical-coefficients`, and `canonical-transfer`
directories with the exact bound files. The checker rewrites only
`LITERATURE_INDEPENDENT_REVIEW.json`, deterministically. It does not
download literature, rerun the 512 coefficient scan, alter author
evidence, or certify a formal proof gate.
