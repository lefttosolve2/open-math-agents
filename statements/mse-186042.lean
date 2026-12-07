import Mathlib

/-!
# x ↦ x/√(x² + 1) is a bijection of ℝ onto (−1, 1)

The question: show that `f(x) = x/√(x² + 1)` is a bijection of `ℝ` onto `{y : −1 < y < 1}`. `|x| < √(x² + 1)` puts the values in `(−1, 1)`; `f(x) = f(y)` gives `x² = y²`, hence equal denominators and `x = y`; and `y ∈ (−1, 1)` is the value at `y/√(1 − y²)`.

Source: https://math.stackexchange.com/questions/186042
-/

namespace OMA.S_mse_186042

theorem main : Set.BijOn (fun x : ℝ => x / Real.sqrt (x ^ 2 + 1)) Set.univ (Set.Ioo (-1) 1) := by
  sorry

end OMA.S_mse_186042
