import Mathlib

/-!
# If inf f' > 0 for a C¹ function f : ℝ → ℝ, then f has a zero

The question: let `f : ℝ → ℝ` be continuously differentiable with `δ = inf f'(x) > 0`; prove `f(a) = 0` for some `a`. Formalized with `δ = sInf (range f')`; in Lean an unbounded-below set has `sInf = 0`, so the hypothesis also gives that `f'` is bounded below. By the mean value theorem `f(x) ≥ f(0) + δx` for `x ≥ 0` and `f(x) ≤ f(0) + δx` for `x ≤ 0`; at `x = ±(|f(0)|/δ + 1)` the signs differ, and the intermediate value theorem gives a zero.

Source: https://math.stackexchange.com/questions/2191182
-/

namespace OMA.S_mse_2191182

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → 0 < sInf (Set.range (deriv f)) → ∃ a, f a = 0 := by
  sorry

end OMA.S_mse_2191182
