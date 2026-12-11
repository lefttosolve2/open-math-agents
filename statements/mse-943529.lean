import Mathlib

/-!
# If 1/a + 1/b + 1/c = 1/(a + b + c), then aⁿ + bⁿ + cⁿ = (a + b + c)ⁿ for odd n

The question: for nonzero reals `a, b, c` with `1/a + 1/b + 1/c = 1/(a + b + c)`, prove that `aⁿ + bⁿ + cⁿ = (a + b + c)ⁿ` for every odd integer `n`. Stated for odd natural `n`; `a + b + c ≠ 0` is added so the right side of the condition is defined. Clearing denominators, the condition says `(a + b)(b + c)(c + a) = 0`; so two of the numbers are opposite, and for odd `n` their powers cancel.

Source: https://math.stackexchange.com/questions/943529
-/

namespace OMA.S_mse_943529

theorem main : ∀ (a b c : ℝ) (n : ℕ), a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c ≠ 0 → 1 / a + 1 / b + 1 / c = 1 / (a + b + c) → Odd n → a ^ n + b ^ n + c ^ n = (a + b + c) ^ n := by
  sorry

end OMA.S_mse_943529
