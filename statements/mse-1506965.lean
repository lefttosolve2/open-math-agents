import Mathlib

/-!
# If f(0) > 0 and f(1) = 0, there is a smallest zero of f in [0, 1]

The question: suppose `f : [0,1] → ℝ` is continuous, `f(0) > 0` and `f(1) = 0`; prove there is a smallest point of `[0,1]` where `f` takes the value `0`. Stated for `f : ℝ → ℝ` continuous on `[0,1]`. The zero set of `f` in `[0,1]` is closed, nonempty (it contains `1`) and bounded below, so it contains its infimum.

Source: https://math.stackexchange.com/questions/1506965
-/

namespace OMA.S_mse_1506965

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → 0 < f 0 → f 1 = 0 → ∃ c ∈ Set.Icc (0 : ℝ) 1, f c = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 → c ≤ x := by
  sorry

end OMA.S_mse_1506965
