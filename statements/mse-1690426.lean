import Mathlib

/-!
# ∑ 1/√(n(n+1)) diverges

The question: show the divergence of `∑_{n=1}^∞ 1/√(n(n+1))`. Stated with the index shifted to start at `0`, as `¬ Summable`. `√((n+1)(n+2)) ≤ n + 2`, so the terms are at least `1/(n+2)`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/1690426
-/

namespace OMA.S_mse_1690426

theorem main : ¬ Summable (fun n : ℕ => 1 / Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  sorry

end OMA.S_mse_1690426
