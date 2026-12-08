import Mathlib

/-!
# Σ 1/(n · ⁿ√n) diverges

The question: does `Σ_{n=1}^∞ 1/(n ⁿ√n)` converge? It is not a p-series with a fixed `p > 1`, and it diverges. Here `ⁿ√n = n^(1/n)` (a real power); the `n = 0` term is `1/0 = 0` in Lean and changes nothing. Since `n ≤ 2ⁿ`, `n^(1/n) ≤ 2`, so the terms are at least `1/(2n)`.

Source: https://math.stackexchange.com/questions/300243
-/

namespace OMA.S_mse_300243

theorem main : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) * (n : ℝ) ^ (1 / (n : ℝ)))) := by
  sorry

end OMA.S_mse_300243
