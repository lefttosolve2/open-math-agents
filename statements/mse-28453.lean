import Mathlib

/-!
# Σ (1/n − 1)^(n²) converges

The question: does `Σ_{n≥1} (1/n − 1)^(n²)` converge (Wolfram Alpha said no)? It converges, absolutely. The series is indexed from `n = 0` here; that term is `(1/0 − 1)^0 = 1` in Lean and does not affect convergence. For `n ≥ 1`, `|1/n − 1|^(n²) = ((1 − 1/n)ⁿ)ⁿ ≤ e^(−n)`.

Source: https://math.stackexchange.com/questions/28453
-/

namespace OMA.S_mse_28453

theorem main : Summable (fun n : ℕ => (1 / (n : ℝ) - 1) ^ (n ^ 2)) := by
  sorry

end OMA.S_mse_28453
