import Mathlib

/-!
# In a triangle with angles in (0, π/2], sin A + sin B + sin C > 2

The question asks: in a triangle `ABC` with `A, B, C ∈ (0, π/2]`, show that `sin A + sin B + sin C > 2`.
Formalized here with real angles in `(0, π/2]` summing to `π`.

Source: https://math.stackexchange.com/questions/499353
-/

namespace OMA.S_mse_499353

theorem main : ∀ A B C : ℝ, 0 < A → A ≤ Real.pi / 2 → 0 < B → B ≤ Real.pi / 2 → 0 < C → C ≤ Real.pi / 2 → A + B + C = Real.pi → Real.sin A + Real.sin B + Real.sin C > 2 := by
  sorry

end OMA.S_mse_499353
