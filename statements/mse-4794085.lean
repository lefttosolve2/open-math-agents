import Mathlib

/-!
# Σ 1/(n³ − 5n) converges

The question: does `Σ_{n ≥ 1} 1/(n³ − 5n)` converge? Yes. For `n ≥ 4`, `n³ − 5n > 0` and `(n + 1)³ ≤ 14(n³ − 5n)`, so `|1/(n³ − 5n)| ≤ 14/(n + 1)³` for every `n` (the first terms are checked directly), and `Σ 1/(n + 1)³` converges. The `n = 0` term is `1/0 = 0` in Lean.

Source: https://math.stackexchange.com/questions/4794085
-/

namespace OMA.S_mse_4794085

theorem main : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 - 5 * n)) := by
  sorry

end OMA.S_mse_4794085
