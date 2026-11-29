import Mathlib

/-!
# A259560: Primes p = 2*k*q + 1 with q an odd prime and 2*k <= q - 3

Source: https://oeis.org/A259560
Credit: @trnorga

A259560 lists the primes `p` of the shape `p = 2*k*q + 1`, where `k` is a positive integer,
`q` is an odd prime and `2*k <= q - 3`; the first terms are 11, 23, 29, 47, 53, 59, 67, 79
(e.g. 11 = 2*1*5 + 1, 29 = 2*2*7 + 1, 67 = 2*3*11 + 1).

The comment on the entry states that the sequence is associated with the conjecture in A245664
that `p + q` is prime-partitionable. That is the statement below: whenever `q` and `p = 2*k*q + 1`
are as above, the number `p + q` is prime-partitionable.

Prime-partitionable numbers are the Holsztynski-Strube notion used in A059756: `m` is
prime-partitionable when the primes below `m` admit a 2-partition `{P1, P2}` such that for every
decomposition `m = n1 + n2` into two odd positive parts, some prime in `P1` divides `n1` or some
prime in `P2` divides `n2` (see the PARI program and the comments of A059756 and A245664).

Conventions: `q - 3` and `m - n1` are natural-number subtractions; they are only used where the
truncation cannot bite, namely `3 <= q` and `n1 < m`. The sharpening recorded in A245664, that the
partition can be taken with `P1 = {q, p}`, is a remark and is not part of this statement.
-/

namespace OMA.S_oeis_a259560

/-- `m` is prime-partitionable (Holsztynski-Strube, as in A059756): the primes below `m` split
into two classes `P1`, `P2` so that every decomposition of `m` into two odd positive parts
`n1 + n2` has a prime divisor of `n1` in `P1` or a prime divisor of `n2` in `P2`. -/
def PrimePartitionable (m : ℕ) : Prop :=
  ∃ P1 P2 : Finset ℕ,
    (∀ r : ℕ, r ∈ P1 ∨ r ∈ P2 ↔ r.Prime ∧ r < m) ∧
    Disjoint P1 P2 ∧
    ∀ n1 : ℕ, 1 ≤ n1 → n1 < m → Odd n1 →
      ∃ p1 ∈ P1, ∃ p2 ∈ P2, p1 ∣ n1 ∨ p2 ∣ (m - n1)

theorem main :
    ∀ q k : ℕ, q.Prime → Odd q → 0 < k → 2 * k ≤ q - 3 →
      (2 * k * q + 1).Prime → PrimePartitionable (2 * k * q + 1 + q) := by
  sorry

end OMA.S_oeis_a259560
