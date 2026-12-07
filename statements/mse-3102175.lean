import Mathlib

/-!
# lim_{x→0} (x + sgn x) does not exist

The question: show that `lim_{x→0} (x + sgn(x))` does not exist (the post uses the sequential divergence criterion). The limit is over `x ≠ 0`. From the right the function is `x + 1 → 1`, from the left `x − 1 → −1`, and a limit `L` would equal both.

Source: https://math.stackexchange.com/questions/3102175
-/

namespace OMA.S_mse_3102175

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => x + Real.sign x) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_3102175
