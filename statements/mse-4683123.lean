import Mathlib

/-!
# Σ ((1 + cos n)/(2 + cos n))^{2n} converges

The question: does `Σ_{n ≥ 1} ((1 + cos n)/(2 + cos n))^{2n}` converge? (The asker guessed it diverges.) It converges: since `−1 ≤ cos n ≤ 1`, `0 ≤ (1 + cos n)/(2 + cos n) ≤ 2/3`, so the term is at most `(4/9)ⁿ`. The `n = 0` term is `1` here; one extra term does not change convergence.

Source: https://math.stackexchange.com/questions/4683123
-/

namespace OMA.S_mse_4683123

theorem main : Summable (fun n : ℕ => ((1 + Real.cos n) / (2 + Real.cos n)) ^ (2 * n)) := by
  sorry

end OMA.S_mse_4683123
