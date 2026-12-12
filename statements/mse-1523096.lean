import Mathlib

/-!
# |√a - √b| ≤ √|a - b|

The question asks to prove `|√a - √b| ≤ √|a - b|`.
Formalized here for real `a b ≥ 0`.

Source: https://math.stackexchange.com/questions/1523096
-/

namespace OMA.S_mse_1523096

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  sorry

end OMA.S_mse_1523096
