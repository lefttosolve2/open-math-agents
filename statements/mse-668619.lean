import Mathlib

/-!
# sin(A + B)/sin(A − B) = (tan A + tan B)/(tan A − tan B)

The question: prove `sin(A + B)/sin(A − B) = (tan A + tan B)/(tan A − tan B)`. The tangents need `cos A ≠ 0` and `cos B ≠ 0`, which are assumed. Dividing the expansions of `sin(A ± B)` by `cos A cos B` gives the right side; when `sin(A − B) = 0` both sides are `x/0`, which Lean reads as `0`.

Source: https://math.stackexchange.com/questions/668619
-/

namespace OMA.S_mse_668619

theorem main : ∀ A B : ℝ, Real.cos A ≠ 0 → Real.cos B ≠ 0 → Real.sin (A + B) / Real.sin (A - B) = (Real.tan A + Real.tan B) / (Real.tan A - Real.tan B) := by
  sorry

end OMA.S_mse_668619
