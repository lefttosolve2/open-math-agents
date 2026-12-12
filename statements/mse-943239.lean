import Mathlib

/-!
# P² = P implies Pⁿ = P

The question asks: to prove by induction that `Pⁿ = P` when `P² = P`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/943239
-/

namespace OMA.S_mse_943239

theorem main : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ), P * P = P → ∀ n : ℕ, 1 ≤ n → P ^ n = P := by
  sorry

end OMA.S_mse_943239
