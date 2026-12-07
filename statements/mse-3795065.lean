import Mathlib

/-!
# If B*A = 0, then ker(A + B) = ker A ∩ ker B

The question: on a finite-dimensional unitary space, `A` and `B` are operators with `B*A = 0`; prove `ker(A + B) = ker A ∩ ker B`. Stated for complex `n × n` matrices, with `B*` the conjugate transpose. If `(A + B)v = 0`, then `0 = B*(A + B)v = B*Bv`, so `Bv = 0` and then `Av = 0`.

Source: https://math.stackexchange.com/questions/3795065
-/

namespace OMA.S_mse_3795065

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), B.conjTranspose * A = 0 → ∀ v : Fin n → ℂ, (A + B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0 := by
  sorry

end OMA.S_mse_3795065
