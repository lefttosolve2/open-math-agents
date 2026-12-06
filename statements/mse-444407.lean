import Mathlib

/-!
# cos(x+y)cos(x−y) − sin(x+y)sin(x−y) = cos²x − sin²x

The question: show `cos(x+y)cos(x−y) − sin(x+y)sin(x−y) = cos²x − sin²x`. The left side is `cos((x+y) + (x−y)) = cos 2x`.

Source: https://math.stackexchange.com/questions/444407
-/

namespace OMA.S_mse_444407

theorem main : ∀ x y : ℝ, Real.cos (x + y) * Real.cos (x - y) - Real.sin (x + y) * Real.sin (x - y) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  sorry

end OMA.S_mse_444407
