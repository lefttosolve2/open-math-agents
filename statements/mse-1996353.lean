import Mathlib

/-!
# If AB = 0 with B ≠ 0, then det A = 0

The question: square matrices `A, B` with `B ≠ 0` and `AB = 0`; prove `det A = 0`. Stated for `n × n` matrices over a field. If `det A ≠ 0`, `A` is invertible and `B = A⁻¹(AB) = 0`.

Source: https://math.stackexchange.com/questions/1996353
-/

namespace OMA.S_mse_1996353

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), B ≠ 0 → A * B = 0 → A.det = 0 := by
  sorry

end OMA.S_mse_1996353
