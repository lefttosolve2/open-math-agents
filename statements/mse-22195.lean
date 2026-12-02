import Mathlib

/-!
# If A^2 = 0 then A is not invertible

The question asks for a proof that an `n × n` matrix `A` with `A^2 = 0` is not invertible.
Formalized here: for a field `K`, `n ≥ 1` and `A : Matrix (Fin n) (Fin n) K` with `A ^ 2 = 0`,
`A` is not a unit.

Source: https://math.stackexchange.com/questions/22195
-/

namespace OMA.S_mse_22195

theorem main : ∀ (n : ℕ) (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K), 0 < n → A ^ 2 = 0 → ¬ IsUnit A := by
  sorry

end OMA.S_mse_22195
