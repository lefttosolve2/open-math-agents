import Mathlib

/-!
# Continuous f on [0,1] with f(0) = 1, f(1) = 0 has f(c) = c for some c ∈ (0,1)

The question: if `f` is continuous on `[0,1]` with `f(0) = 1` and `f(1) = 0`, prove there is `c ∈ (0,1)` with `f(c) = c`. Apply the intermediate value theorem to `f(x) − x`, which is `1` at `0` and `−1` at `1`; the zero is neither `0` nor `1`.

Source: https://math.stackexchange.com/questions/2197020
-/

namespace OMA.S_mse_2197020

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → f 0 = 1 → f 1 = 0 → ∃ c ∈ Set.Ioo (0 : ℝ) 1, f c = c := by
  sorry

end OMA.S_mse_2197020
