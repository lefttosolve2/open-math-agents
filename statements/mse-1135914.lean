import Mathlib

/-!
# sin^7 x + cos^7 x < 1 for 0 < x < π/2

The question asks for a proof that `sin^7 x + cos^7 x < 1` when `0 < x < π/2`.
Formalized here: for a real `x` with `0 < x` and `x < π / 2`, `Real.sin x ^ 7 + Real.cos x ^ 7 < 1`.

Source: https://math.stackexchange.com/questions/1135914
-/

namespace OMA.S_mse_1135914

theorem main : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → Real.sin x ^ 7 + Real.cos x ^ 7 < 1 := by
  sorry

end OMA.S_mse_1135914
