import Mathlib

/-!
# The complement of the set of numbers `4mn - m - n`

Source: https://mathoverflow.net/questions/335422
Problem posted on MathOverflow (CC BY-SA 4.0).

The numbers `4mn - m - n` with `m, n` positive integers form the set
`A = {2, 5, 8, 11, 12, 14, 17, ...}`, and its complement in the positive integers is
`B = {1, 3, 4, 6, 7, 9, 10, 13, ...}`. The question asks how to describe `B`.

The answer on the thread: since `4(4mn - m - n) + 1 = (4m - 1)(4n - 1)`, a positive integer `k`
lies in `A` exactly when `4k + 1` has a prime divisor `p ≡ 3 (mod 4)`; so `B` consists of the
`k ≥ 1` for which every prime divisor of `4k + 1` is `≡ 1 (mod 4)`.

`main` states this characterization (the subtraction is taken in `ℤ`).
-/

namespace OMA.S_mo_335422

/-- A positive integer `k` is of the form `4mn - m - n` with `m, n ≥ 1` if and only if `4k + 1`
has a prime divisor congruent to `3` modulo `4`. -/
theorem main : ∀ k : ℕ, 0 < k →
    ((∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (k : ℤ) = 4 * m * n - m - n) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ 4 * k + 1 ∧ p % 4 = 3) := by
  sorry

end OMA.S_mo_335422
