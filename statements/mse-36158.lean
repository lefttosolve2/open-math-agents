import Mathlib

/-!
# For a > 0, ax = cos(πx) has exactly one solution in [0, 1]

The question: prove that `a x = cos(π x)` has exactly one solution with `0 ≤ x ≤ 1`, where `a` is any positive real number. Existence is the intermediate value theorem; uniqueness holds because `a x` is increasing and `cos(π x)` is decreasing on `[0, 1]`.

Source: https://math.stackexchange.com/questions/36158
-/

namespace OMA.S_mse_36158

theorem main : ∀ a : ℝ, 0 < a → ∃! x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ a * x = Real.cos (Real.pi * x) := by
  sorry

end OMA.S_mse_36158
