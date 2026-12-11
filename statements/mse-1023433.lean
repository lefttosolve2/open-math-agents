import Mathlib

/-!
# |x+y|^p ≤ 2^p(|x|^p + |y|^p) for p > 0

The question: why is `|x + y|^p ≤ 2^p(|x|^p + |y|^p)` true for all real `x, y` and all `p > 0`? Here `^p` is the real power.

Source: https://math.stackexchange.com/questions/1023433
-/

namespace OMA.S_mse_1023433

theorem main : ∀ p : ℝ, 0 < p → ∀ x y : ℝ, |x + y| ^ p ≤ 2 ^ p * (|x| ^ p + |y| ^ p) := by
  sorry

end OMA.S_mse_1023433
