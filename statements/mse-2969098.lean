import Mathlib

/-!
# The relativistic sum of two velocities of size at most c has size at most c

The question: with `u = (u′ + v)/(1 + u′v/c²)` and `|u′|, |v| ≤ c`, prove `|u| ≤ c`. Stated for `c > 0`, with the added hypothesis that the denominator `1 + u′v/c²` is nonzero (for `u′ = c`, `v = −c` the formula reads `0/0`). Then the denominator is positive, and `|u′ + v| ≤ c + u′v/c` because `(c − u′)(c − v) ≥ 0` and `(c + u′)(c + v) ≥ 0`.

Source: https://math.stackexchange.com/questions/2969098
-/

namespace OMA.S_mse_2969098

theorem main : ∀ c u v : ℝ, 0 < c → |u| ≤ c → |v| ≤ c → 1 + u * v / c ^ 2 ≠ 0 → |(u + v) / (1 + u * v / c ^ 2)| ≤ c := by
  sorry

end OMA.S_mse_2969098
