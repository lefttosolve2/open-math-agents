import Mathlib

/-!
# QM-AM inequality

The question asks for a proof of `(x_1^2 + ... + x_n^2)/n ≥ ((x_1 + ... + x_n)/n)^2`.
Formalized here: for `n ≥ 1` and reals `x_0, ..., x_{n-1}`, the inequality holds.

Source: https://math.stackexchange.com/questions/1249986
-/

namespace OMA.S_mse_1249986

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) / n ≥ ((∑ i, x i) / n) ^ 2 := by
  sorry

end OMA.S_mse_1249986
