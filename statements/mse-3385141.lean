import Mathlib

/-!
# If A is 4 × 2 and B is 2 × 4, then AB is not invertible

The question: `A` is `4 × 2` and `B` is `2 × 4`; prove that `AB` is not invertible. Stated over any field. `rank(AB) ≤ rank A ≤ 2`, while an invertible `4 × 4` matrix has rank `4`.

Source: https://math.stackexchange.com/questions/3385141
-/

namespace OMA.S_mse_3385141

theorem main : ∀ (K : Type) [Field K] (A : Matrix (Fin 4) (Fin 2) K) (B : Matrix (Fin 2) (Fin 4) K), ¬ IsUnit (A * B) := by
  sorry

end OMA.S_mse_3385141
