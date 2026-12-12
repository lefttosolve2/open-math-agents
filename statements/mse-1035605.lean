import Mathlib

/-!
# x ≥ sin x on [0, π/4]

The question asks for a proof that `x ≥ sin x` on `[0, π/4]`.
Formalized here: for real `x` with `0 ≤ x ≤ π/4`, `Real.sin x ≤ x`.

Source: https://math.stackexchange.com/questions/1035605
-/

namespace OMA.S_mse_1035605

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 4 → Real.sin x ≤ x := by
  sorry

end OMA.S_mse_1035605
