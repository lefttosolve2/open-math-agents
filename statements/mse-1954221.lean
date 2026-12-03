import Mathlib

/-!
# The product of unitary matrices is unitary

The question asks for a proof that the product of two unitary matrices is unitary.
Formalized here: that statement for complex `n × n` matrices.

Source: https://math.stackexchange.com/questions/1954221
-/

namespace OMA.S_mse_1954221

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A ∈ Matrix.unitaryGroup (Fin n) ℂ →
    B ∈ Matrix.unitaryGroup (Fin n) ℂ → A * B ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  sorry

end OMA.S_mse_1954221
