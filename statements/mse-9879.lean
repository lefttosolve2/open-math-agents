import Mathlib

/-!
# If 0 < a < 1 then √a > a

The question asks to prove that if `a` is a real number with `0 < a < 1`, then `√a > a`.

Source: https://math.stackexchange.com/questions/9879
-/

namespace OMA.S_mse_9879

theorem main : ∀ a : ℝ, 0 < a → a < 1 → Real.sqrt a > a := by
  sorry

end OMA.S_mse_9879
