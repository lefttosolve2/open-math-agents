import Mathlib

/-!
# f(x) = 2x + 1 on (0,1) has no maximum value

The question: prove that `f(x) = 2x + 1`, defined on `(0,1)`, has no maximum value. If `c ∈ (0,1)` were a maximum point, then `(c + 1)/2 ∈ (0,1)` gives a larger value.

Source: https://math.stackexchange.com/questions/2166563
-/

namespace OMA.S_mse_2166563

theorem main : ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 2 * x + 1 ≤ 2 * c + 1 := by
  sorry

end OMA.S_mse_2166563
