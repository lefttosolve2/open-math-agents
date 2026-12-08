import Mathlib

/-!
# Σ 1/(√n + √(n + 1)) diverges

The question: does `Σ_{n=1}^∞ 1/(√n + √(n + 1))` converge? It diverges; the statement indexes from `0` with `n ↦ n + 1`, so the terms are `1/(√(n + 1) + √(n + 2))`. Each term equals `√(n + 2) − √(n + 1)`, so the partial sums telescope to `√(N + 1) − 1 → ∞`.

Source: https://math.stackexchange.com/questions/162434
-/

namespace OMA.S_mse_162434

theorem main : ¬ Summable (fun n : ℕ => 1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt ((n : ℝ) + 2))) := by
  sorry

end OMA.S_mse_162434
