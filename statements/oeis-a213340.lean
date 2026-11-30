import Mathlib

/-
# A213340: Numbers which are the values of the quadratic polynomial 5 + 8t + 12k + 16kt on nonnegative integers

Source: https://oeis.org/A213340
Credit: @max-otc
-/

namespace OMA.S_oeis_a213340

theorem main :
    ∀ n : ℕ, n ∈ {m : ℕ | ∃ t k : ℕ, m = 5 + 8 * t + 12 * k + 16 * k * t} ↔
      ∃ t k : ℕ, n = 5 + 8 * t + 12 * k + 16 * k * t := by
  sorry

end OMA.S_oeis_a213340
