import Mathlib

/-!
# lim_{h→0} [f(x + h) − f(x − h)] = 0 for every x does not imply f is continuous

The question (Rudin, Chapter 4, Exercise 1): if `f : ℝ → ℝ` satisfies `lim_{h→0} [f(x + h) − f(x − h)] = 0` for every `x`, must `f` be continuous? No. The limit is taken over the full neighbourhood filter of `0` (at `h = 0` the difference is `0` anyway). The indicator of `{0}` is a counterexample: at `x = 0` the difference vanishes identically, and at `x ≠ 0` it vanishes for `|h| < |x|`.

Source: https://math.stackexchange.com/questions/164723
-/

namespace OMA.S_mse_164723

theorem main : ¬ ∀ f : ℝ → ℝ, (∀ x : ℝ, Filter.Tendsto (fun h => f (x + h) - f (x - h)) (nhds 0) (nhds 0)) → Continuous f := by
  sorry

end OMA.S_mse_164723
