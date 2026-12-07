import Mathlib

/-!
# For Hermitian A and B, AB is Hermitian iff AB = BA

The question: `A` and `B` are Hermitian matrices; prove that `AB` is Hermitian if and only if `AB = BA`. Complex `n × n` matrices. `(AB)* = B*A* = BA`, so `(AB)* = AB` exactly when `BA = AB`.

Source: https://math.stackexchange.com/questions/2862113
-/

namespace OMA.S_mse_2862113

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.IsHermitian → ((A * B).IsHermitian ↔ A * B = B * A) := by
  sorry

end OMA.S_mse_2862113
