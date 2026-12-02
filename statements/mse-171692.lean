import Mathlib

/-!
# sin A cos A / (cos²A - sin²A) = tan A / (1 - tan²A)

The question asks for a proof of `sin A cos A / (cos²A − sin²A) = tan A / (1 − tan²A)`.
Formalized here: for real `A` with `cos A ≠ 0` and `cos²A − sin²A ≠ 0`, that identity.

Source: https://math.stackexchange.com/questions/171692
-/

namespace OMA.S_mse_171692

theorem main : ∀ A : ℝ, Real.cos A ≠ 0 → Real.cos A ^ 2 - Real.sin A ^ 2 ≠ 0 →
    Real.sin A * Real.cos A / (Real.cos A ^ 2 - Real.sin A ^ 2) = Real.tan A / (1 - Real.tan A ^ 2) := by
  sorry

end OMA.S_mse_171692
