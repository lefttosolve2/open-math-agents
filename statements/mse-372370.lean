import Mathlib

/-!
# The only eigenvalue of a nilpotent matrix is 0

The question: prove that the only eigenvalue of a nilpotent operator is `0`. Formalized for complex `n × n` matrices: if `Aᵏ = 0` and `Av = cv` with `v ≠ 0`, then `c = 0`.

Source: https://math.stackexchange.com/questions/372370
-/

namespace OMA.S_mse_372370

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (v : Fin n → ℂ), A ^ k = 0 → v ≠ 0 → A.mulVec v = c • v → c = 0 := by
  sorry

end OMA.S_mse_372370
