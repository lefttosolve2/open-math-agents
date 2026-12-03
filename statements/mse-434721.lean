import Mathlib

/-!
# a_n - a_(n-1) tends to 0 for a convergent sequence

The question asks for a proof that if `a_n` converges then `b_n = a_n - a_(n-1)` tends to `0`.
Formalized here: if `a_n → L` then `a_(n+1) - a_n → 0`.

Source: https://math.stackexchange.com/questions/434721
-/

namespace OMA.S_mse_434721

theorem main : ∀ (a : ℕ → ℝ) (L : ℝ), Filter.Tendsto a Filter.atTop (nhds L) → Filter.Tendsto (fun n => a (n + 1) - a n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_434721
