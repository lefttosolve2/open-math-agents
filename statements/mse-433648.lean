import Mathlib

/-!
# Integer solutions of 246x + 217y = 3

The question asks for all integer solutions of `246x + 217y = 3`. They are `x = 45 + 217t`,
`y = -51 - 246t` for `t ∈ ℤ`.

Source: https://math.stackexchange.com/questions/433648
-/

namespace OMA.S_mse_433648

theorem main : ∀ x y : ℤ, 246 * x + 217 * y = 3 ↔ ∃ t : ℤ, x = 45 + 217 * t ∧ y = -51 - 246 * t := by
  sorry

end OMA.S_mse_433648
