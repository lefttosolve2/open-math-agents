import Mathlib

/-!
# The series of log(n)/n^2 converges

The question asks to show that `∑_{n≥1} log(n)/n^2` converges.
Formalized here as summability over `ℝ` of `log n / n^2` for `n ≥ 0` (the `n = 0` term is `0` in Lean and the terms are nonnegative).

Source: https://math.stackexchange.com/questions/2313496
-/

namespace OMA.S_mse_2313496

theorem main : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  sorry

end OMA.S_mse_2313496
