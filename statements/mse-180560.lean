import Mathlib

/-!
# Σ 1/(n² log n) converges

The question: why does `Σ_{n≥2} 1/(n² log n)` converge (the asker compared with `1/n` and concluded divergence)? It converges: for `n ≥ 2`, `log n ≥ log 2 > 0`, so the term is at most `(1/log 2)·(1/n²)`. The series is indexed from `n = 0` here; the terms at `n = 0, 1` are `0` in Lean (division by `0`) and do not affect convergence.

Source: https://math.stackexchange.com/questions/180560
-/

namespace OMA.S_mse_180560

theorem main : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2 * Real.log n)) := by
  sorry

end OMA.S_mse_180560
