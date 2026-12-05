import Mathlib

/-!
# If A³ = I and I + A + A² ≠ 0, then 1 is an eigenvalue of A

The question: let `A` be an `n × n` matrix over a field with `A³ = I` and `I + A + A² ≠ 0`; show that `1` is an eigenvalue of `A`. Stated as the existence of a nonzero `v` with `Av = v`. Take a nonzero column `v = (I + A + A²)e_j`; then `Av = (A + A² + A³)e_j = (A + A² + I)e_j = v`.

Source: https://math.stackexchange.com/questions/831290
-/

namespace OMA.S_mse_831290

theorem main : ∀ (n : ℕ) (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K), A ^ 3 = 1 → 1 + A + A ^ 2 ≠ 0 → ∃ v : Fin n → K, v ≠ 0 ∧ A.mulVec v = v := by
  sorry

end OMA.S_mse_831290
