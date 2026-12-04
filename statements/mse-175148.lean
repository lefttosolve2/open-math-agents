import Mathlib

/-!
# sin(A+B)/cos(A-B) = (tan A + tan B)/(1 + tan A tan B)

The question asks to prove `sin(A + B) / cos(A - B) = (tan A + tan B) / (1 + tan A tan B)`.
Formalized here for all real `A`, `B` with `cos A ≠ 0` and `cos B ≠ 0`, using Mathlib division (both sides are `0` when `cos(A - B) = 0`).

Source: https://math.stackexchange.com/questions/175148
-/

namespace OMA.S_mse_175148

theorem main : ∀ A B : ℝ, Real.cos A ≠ 0 → Real.cos B ≠ 0 → Real.sin (A + B) / Real.cos (A - B) = (Real.tan A + Real.tan B) / (1 + Real.tan A * Real.tan B) := by
  sorry

end OMA.S_mse_175148
