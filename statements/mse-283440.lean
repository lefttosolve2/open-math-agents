import Mathlib

/-!
# exp(h/(1 + h)) ≤ 1 + h for h > −1

The question asks how to prove that `exp(h/(1 + h)) ≤ 1 + h` for all `h > −1`.

Source: https://math.stackexchange.com/questions/283440
-/

namespace OMA.S_mse_283440

theorem main : ∀ h : ℝ, -1 < h → Real.exp (h / (1 + h)) ≤ 1 + h := by
  sorry

end OMA.S_mse_283440
