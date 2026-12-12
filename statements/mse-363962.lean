import Mathlib

/-!
# A*A + I is invertible for any complex matrix A

The question asks: for an `m × n` matrix `A`, prove that `A^*A + I` is invertible.
Formalized here for complex matrices, with `A^*` the conjugate transpose.

Source: https://math.stackexchange.com/questions/363962
-/

namespace OMA.S_mse_363962

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ), IsUnit (A.conjTranspose * A + 1) := by
  sorry

end OMA.S_mse_363962
