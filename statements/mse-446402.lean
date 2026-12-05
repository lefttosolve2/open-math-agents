import Mathlib

/-!
# α + β = π/4 implies (1 + tan α)(1 + tan β) = 2

The question: if `α + β = π/4`, prove `(1 + tan α)(1 + tan β) = 2`. Formalized with the hypotheses `cos α ≠ 0` and `cos β ≠ 0`, so both tangents are defined. From `sin(α + β) = cos(α + β)` we get `sin α cos β + cos α sin β = cos α cos β − sin α sin β`, which is the identity after clearing denominators.

Source: https://math.stackexchange.com/questions/446402
-/

namespace OMA.S_mse_446402

theorem main : ∀ α β : ℝ, α + β = Real.pi / 4 → Real.cos α ≠ 0 → Real.cos β ≠ 0 → (1 + Real.tan α) * (1 + Real.tan β) = 2 := by
  sorry

end OMA.S_mse_446402
