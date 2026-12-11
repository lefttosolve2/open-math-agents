import Mathlib

/-!
# cos x - sin x is bounded

The question asks how to show that `f(x) = cos x − sin x` is bounded.
Formalized here: `|cos x − sin x| ≤ 2` for every real `x`.

Source: https://math.stackexchange.com/questions/4511369
-/

namespace OMA.S_mse_4511369

theorem main : ∀ x : ℝ, |Real.cos x - Real.sin x| ≤ 2 := by
  sorry

end OMA.S_mse_4511369
