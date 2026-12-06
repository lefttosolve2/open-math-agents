import Mathlib

/-!
# A182590: Number of distinct prime factors of 2^n - 1 of the form k*n + 1

Source: https://oeis.org/A182590

For `n >= 2` the entry counts the prime divisors `p` of the Mersenne number `2 ^ n - 1` that are
`1` modulo `n`, i.e. those of the form `k * n + 1`; a prime divisor `p` of `2 ^ n - 1` is counted
once, whatever its multiplicity in `2 ^ n - 1`.

Encoding:
* `a n` is `(2 ^ n - 1).divisors.filter (fun p => p.Prime ∧ p % n = 1)` counted with `card`.
  `Nat.divisors` is the set of positive divisors, so its prime members are exactly the distinct
  prime factors of `2 ^ n - 1`, and `p % n = 1` says `p` has the form `k * n + 1`.
* `omega n` is the same count without the congruence condition, i.e. A046800(n), the number of
  distinct prime factors of `2 ^ n - 1` (`a n = omega n` means that every one of them is
  `1` modulo `n`).
* The entry's offset is 2 and `main` starts at `n = 2`: at `n = 1` we have `2 ^ 1 - 1 = 1`, so both
  counts are `0` and the implication would claim that `1` is prime.

`main` is the conjecture of the entry (Thomas Ordowski, Sep 08 2017), the converse of the theorem
listed just before it: if `n` is prime then `a(n) = A046800(n)`, and conversely `a(n) = A046800(n)`
should force `n` to be prime.

The values of `a` computed from this definition agree with the entry's data for `n = 2, ..., 120`
(119 terms, checked by factoring `2 ^ n - 1`).

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a182590

/-- A182590(n): the number of distinct prime factors of `2 ^ n - 1` that are `1` modulo `n`. -/
def a (n : ℕ) : ℕ := ((2 ^ n - 1 : ℕ).divisors.filter fun p => Nat.Prime p ∧ p % n = 1).card

/-- A046800(n): the number of distinct prime factors of `2 ^ n - 1`. -/
def omega (n : ℕ) : ℕ := ((2 ^ n - 1).divisors.filter Nat.Prime).card

theorem main : ∀ n : ℕ, 2 ≤ n → a n = omega n → n.Prime := by
  sorry

end OMA.S_oeis_a182590
