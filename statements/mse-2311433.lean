import Mathlib

/-!
# Σ (√(n + 1) − √n) diverges

The question: is `Σ aₙ` with `aₙ = √(n + 1) − √n` convergent or divergent? It diverges: the partial sums telescope, `Σ_{i<N} (√(i + 1) − √i) = √N → ∞`. The sum is indexed from `n = 0`; adding that one term does not change divergence.

Source: https://math.stackexchange.com/questions/2311433
-/

namespace OMA.S_mse_2311433

theorem main : ¬ Summable (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  sorry

end OMA.S_mse_2311433
