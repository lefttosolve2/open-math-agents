import Mathlib

/-!
# If ∑ |a_n − a_{n+1}| < ∞ then (a_n) converges

The question: prove that if `∑ |a_n − a_{n+1}| < ∞` then the real sequence `(a_n)` converges. Stated with the series hypothesis as summability. The partial sums bound `|a_m − a_n|` by a tail of the series, so `(a_n)` is Cauchy, and `ℝ` is complete.

Source: https://math.stackexchange.com/questions/1427490
-/

namespace OMA.S_mse_1427490

theorem main : ∀ a : ℕ → ℝ, Summable (fun n => |a n - a (n + 1)|) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1427490
