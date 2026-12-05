import Mathlib

/-!
# p + q = id and pq = 0 imply p² = p and qp = 0

The question: let `U` be a vector space over a field `F` and `p, q : U → U` linear maps with `p + q = id_U` and `pq = 0`. Prove `p² = p` and `qp = 0`. Products are composition of linear maps. Multiplying `p + q = 1` on the left by `p` gives `p² = p`; then `qp = (1 − p)p = p − p² = 0`.

Source: https://math.stackexchange.com/questions/406235
-/

namespace OMA.S_mse_406235

theorem main : ∀ (F U : Type*) [Field F] [AddCommGroup U] [Module F U] (p q : U →ₗ[F] U), p + q = 1 → p * q = 0 → p * p = p ∧ q * p = 0 := by
  sorry

end OMA.S_mse_406235
