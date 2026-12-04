import Mathlib

/-!
# Every nilpotent 2 by 2 matrix squares to zero

The question asks to show that if `A` is a `2 × 2` matrix with `A^n = 0` for some positive integer `n`, then `A^2 = 0`.
Formalized here for `2 × 2` matrices over an arbitrary field `K`.

Source: https://math.stackexchange.com/questions/3014429
-/

namespace OMA.S_mse_3014429

theorem main : ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), (∃ n : ℕ, 0 < n ∧ A ^ n = 0) → A ^ 2 = 0 := by
  sorry

end OMA.S_mse_3014429
