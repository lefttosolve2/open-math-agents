import Mathlib

/-!
# If AB = A and BA = B, then A and B are idempotent

The question: if `A` and `B` are conformable matrices with `AB = A` and `BA = B`, prove that `A` and `B` are idempotent. Both products force `A` and `B` to be square of the same size; stated for `n × n` matrices over a field. `A² = (AB)A = A(BA) = AB = A`, and symmetrically for `B`.

Source: https://math.stackexchange.com/questions/15553
-/

namespace OMA.S_mse_15553

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A * B = A → B * A = B → A * A = A ∧ B * B = B := by
  sorry

end OMA.S_mse_15553
