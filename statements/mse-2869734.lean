import Mathlib

/-!
# [a, b] is the intersection of the intervals (a - 1/n, b + 1/n)

The question asks to show that `[a,b] = ⋂_{n=1}^{∞} (a - 1/n, b + 1/n)`.
Formalized here for real `a, b`, with the index `n ≥ 1` written as `n + 1` for natural `n`.

Source: https://math.stackexchange.com/questions/2869734
-/

namespace OMA.S_mse_2869734

theorem main : ∀ a b : ℝ, Set.Icc a b = ⋂ n : ℕ, Set.Ioo (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) := by
  sorry

end OMA.S_mse_2869734
