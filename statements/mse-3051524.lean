import Mathlib

/-!
# (eˣ + eʸ)/2 > e^{(x+y)/2} for x ≠ y

The question asks to prove that `(eˣ + eʸ)/2 > e^{(x+y)/2}` where `x ≠ y`.
Formalized here for real `x ≠ y`.

Source: https://math.stackexchange.com/questions/3051524
-/

namespace OMA.S_mse_3051524

theorem main : ∀ x y : ℝ, x ≠ y → (Real.exp x + Real.exp y) / 2 > Real.exp ((x + y) / 2) := by
  sorry

end OMA.S_mse_3051524
