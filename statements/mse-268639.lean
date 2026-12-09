import Mathlib

/-!
# Σ (1/n)^(1 + 1/n) diverges

The question: does `Σ_{n≥1} (1/n)^(1 + 1/n)` converge (the asker suspected it does)? It diverges: `n^(1/n) ≤ 2` since `n ≤ 2ⁿ`, so the term is `(1/n)·n^(−1/n) ≥ 1/(2n)`, and `Σ 1/(2n)` diverges. The series is indexed from `n = 0` here; that term is `0` in Lean.

Source: https://math.stackexchange.com/questions/268639
-/

namespace OMA.S_mse_268639

theorem main : ¬ Summable (fun n : ℕ => (1 / (n : ℝ)) ^ (1 + 1 / (n : ℝ))) := by
  sorry

end OMA.S_mse_268639
