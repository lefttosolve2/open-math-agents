import Mathlib

/-!
# 1 + 1/5 + 1/9 + 1/13 + ⋯ diverges

The question: does `1 + 1/5 + 1/9 + 1/13 + ⋯` converge? It diverges: the `n`-th term (from `n = 0`) is `1/(4n + 1) ≥ (1/5)·1/(n + 1)`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/2128452
-/

namespace OMA.S_mse_2128452

theorem main : ¬ Summable (fun n : ℕ => 1 / (4 * (n : ℝ) + 1)) := by
  sorry

end OMA.S_mse_2128452
