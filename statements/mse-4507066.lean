import Mathlib

/-!
# If a, b have different signs and |a| ≥ |b|, then |a + b| ≤ |a|

The question: `a, b ∈ ℝ` have different signs and `|a| ≥ |b|`; show `|a + b| ≤ |a|`. "Different signs" is read as `ab < 0`. Split on the signs of `a` and `b`.

Source: https://math.stackexchange.com/questions/4507066
-/

namespace OMA.S_mse_4507066

theorem main : ∀ a b : ℝ, a * b < 0 → |b| ≤ |a| → |a + b| ≤ |a| := by
  sorry

end OMA.S_mse_4507066
