import Mathlib

/-!
# Σ n!/√((2n)!) converges

The question: does `Σ_{n≥1} n!/√((2n)!)` converge or diverge? It converges by the ratio test: the ratio of consecutive terms is `(n + 1)/√((2n + 1)(2n + 2)) ≤ 3/4`. The series is indexed from `n = 0` here; that term is `1` and does not affect convergence.

Source: https://math.stackexchange.com/questions/615141
-/

namespace OMA.S_mse_615141

theorem main : Summable (fun n : ℕ => (n.factorial : ℝ) / Real.sqrt ((2 * n).factorial)) := by
  sorry

end OMA.S_mse_615141
