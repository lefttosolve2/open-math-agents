import Mathlib

/-!
# sqrt(a) <= (1 + a)/2

The question asks to prove that `√a ≤ (1 + a)/2`.
Formalized here for real `a ≥ 0`.

Source: https://math.stackexchange.com/questions/191070
-/

namespace OMA.S_mse_191070

theorem main : ∀ a : ℝ, 0 ≤ a → Real.sqrt a ≤ (1 + a) / 2 := by
  sorry

end OMA.S_mse_191070
