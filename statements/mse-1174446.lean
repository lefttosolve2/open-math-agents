import Mathlib

/-!
# The series ∑ (n!)²/(2n)! converges

The question: determine whether `∑_{n ≥ 1} (n!)²/(2n)!` converges, and prove the answer. It converges (stated from `n = 0`, which adds one term). The term is `1/C(2n, n)`, and `C(2n, n) ≥ 2ⁿ` by induction from `(n + 1)·C(2n + 2, n + 1) = 2(2n + 1)·C(2n, n)`, so the series is dominated by `∑ (1/2)ⁿ`.

Source: https://math.stackexchange.com/questions/1174446
-/

namespace OMA.S_mse_1174446

theorem main : Summable (fun n : ℕ => (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2 * n) : ℝ)) := by
  sorry

end OMA.S_mse_1174446
