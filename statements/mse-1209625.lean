import Mathlib

/-!
# The fifth power of any integer is 11k, 11k + 1 or 11k - 1

The question asks to show that the `5`th power of any integer is of the form `11k`, `11k + 1` or `11k - 1`.
Formalized here for all integers `x`, with `k ∈ ℤ`.

Source: https://math.stackexchange.com/questions/1209625
-/

namespace OMA.S_mse_1209625

theorem main : ∀ x : ℤ, ∃ k : ℤ, x ^ 5 = 11 * k ∨ x ^ 5 = 11 * k + 1 ∨ x ^ 5 = 11 * k - 1 := by
  sorry

end OMA.S_mse_1209625
