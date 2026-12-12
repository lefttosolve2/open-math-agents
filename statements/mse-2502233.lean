import Mathlib

/-!
# |a + b| + |a − b| ≥ |a| + |b|

The question: prove `|a + b| + |a − b| ≥ |a| + |b|` for real `a, b`. The triangle inequality gives `2|a| = |(a + b) + (a − b)| ≤ |a + b| + |a − b|` and `2|b| = |(a + b) + (b − a)| ≤ |a + b| + |a − b|`; add and halve.

Source: https://math.stackexchange.com/questions/2502233
-/

namespace OMA.S_mse_2502233

theorem main : ∀ a b : ℝ, |a| + |b| ≤ |a + b| + |a - b| := by
  sorry

end OMA.S_mse_2502233
