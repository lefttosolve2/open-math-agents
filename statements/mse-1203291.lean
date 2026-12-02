import Mathlib

/-!
# (√x + √y)/2 ≤ √((x+y)/2)

The question asks for a quick proof of `(√x + √y)/2 ≤ √((x+y)/2)`.
Formalized here for real `x y ≥ 0`.

Source: https://math.stackexchange.com/questions/1203291
-/

namespace OMA.S_mse_1203291

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (Real.sqrt x + Real.sqrt y) / 2 ≤ Real.sqrt ((x + y) / 2) := by
  sorry

end OMA.S_mse_1203291
