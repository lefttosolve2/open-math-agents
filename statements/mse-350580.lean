import Mathlib

/-!
# Σ (√(n + 1) − √n)/n converges

The question: does `Σ_{n≥1} (√(n + 1) − √n)/n` converge? It converges: `(√(n + 1) − √n)/n = 1/(n(√(n + 1) + √n)) ≤ 1/n^(3/2)`. The sum is indexed from `n = 0`; that term is `0`, since division by zero is `0` in Lean.

Source: https://math.stackexchange.com/questions/350580
-/

namespace OMA.S_mse_350580

theorem main : Summable (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) / n) := by
  sorry

end OMA.S_mse_350580
