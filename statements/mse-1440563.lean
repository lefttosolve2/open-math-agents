import Mathlib

/-!
# a^n is not bounded above for a > 1

The question asks to show that `a^n` is not bounded above.
Formalized here: for real `a > 1`, every real `M` is below some `a^n`.

Source: https://math.stackexchange.com/questions/1440563
-/

namespace OMA.S_mse_1440563

theorem main : ∀ a : ℝ, 1 < a → ∀ M : ℝ, ∃ n : ℕ, M < a ^ n := by
  sorry

end OMA.S_mse_1440563
