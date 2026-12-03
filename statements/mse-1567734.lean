import Mathlib

/-!
# e^((x+y)/2) < (e^x + e^y)/2 for x ≠ y

The question asks to prove `e^((x+y)/2) < (e^x + e^y)/2` for `x ≠ y`.
Formalized here for real `x y`.

Source: https://math.stackexchange.com/questions/1567734
-/

namespace OMA.S_mse_1567734

theorem main : ∀ x y : ℝ, x ≠ y → Real.exp ((x + y) / 2) < (Real.exp x + Real.exp y) / 2 := by
  sorry

end OMA.S_mse_1567734
