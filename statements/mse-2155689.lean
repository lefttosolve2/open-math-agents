import Mathlib

/-!
# Concave g on [0,1] with g(0) = 0, g(1) = β has g(z) ≥ βz

The question: if `g : [0,1] → ℝ` is concave with `g(0) = 0` and `g(1) = β`, then `g(z) ≥ βz` for `z ∈ [0,1]`. Formalized with `g : ℝ → ℝ` concave on `[0,1]`. Write `z = (1 − z)·0 + z·1` and apply concavity.

Source: https://math.stackexchange.com/questions/2155689
-/

namespace OMA.S_mse_2155689

theorem main : ∀ g : ℝ → ℝ, ∀ β : ℝ, ConcaveOn ℝ (Set.Icc 0 1) g → g 0 = 0 → g 1 = β → ∀ z ∈ Set.Icc (0 : ℝ) 1, β * z ≤ g z := by
  sorry

end OMA.S_mse_2155689
