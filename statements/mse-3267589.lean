import Mathlib

/-!
# 257 + 32 cos 4t > 256 cos² t for all real t

The question asks to prove that `257 + 32 cos 4t > 256 cos² t` for all real `t`.

Source: https://math.stackexchange.com/questions/3267589
-/

namespace OMA.S_mse_3267589

theorem main : ∀ t : ℝ, 257 + 32 * Real.cos (4 * t) > 256 * Real.cos t ^ 2 := by
  sorry

end OMA.S_mse_3267589
