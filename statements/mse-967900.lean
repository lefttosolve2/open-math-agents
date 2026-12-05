import Mathlib

/-!
# a^2 + 5 is never divisible by 4

The question asks to show that for any integer `a`, `a² + 5` is not divisible by `4`.
Formalized here: `∀ a : ℤ, ¬ (4 : ℤ) ∣ a ^ 2 + 5`.

Source: https://math.stackexchange.com/questions/967900
-/

namespace OMA.S_mse_967900

theorem main : ∀ a : ℤ, ¬ (4 : ℤ) ∣ a ^ 2 + 5 := by
  sorry

end OMA.S_mse_967900
