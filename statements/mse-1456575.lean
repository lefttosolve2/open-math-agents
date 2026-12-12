import Mathlib

/-!
# |4ax^3 - 2bx - a + b| <= 1 on [0, 1] with a > 0 gives -1 < a + b <= 3

The question asks to show that if `a > 0` and `|4ax^3 - 2bx - a + b| ≤ 1` for all `x ∈ [0, 1]`, then `-1 < a + b ≤ 3`.
Formalized here for real `a, b` exactly so.

Source: https://math.stackexchange.com/questions/1456575
-/

namespace OMA.S_mse_1456575

theorem main : ∀ a b : ℝ, 0 < a → (∀ x ∈ Set.Icc (0 : ℝ) 1, |4 * a * x ^ 3 - 2 * b * x - a + b| ≤ 1) → -1 < a + b ∧ a + b ≤ 3 := by
  sorry

end OMA.S_mse_1456575
