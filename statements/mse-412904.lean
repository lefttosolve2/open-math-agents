import Mathlib

/-!
# det(BA) = 0 when A is m × n and B is n × m with m < n

The question: prove `det(BA) = 0` when `m < n`, `A ∈ M_{m×n}`, `B ∈ M_{n×m}`. Formalized for real matrices. `BA` is `n × n` but has rank at most `rank A ≤ m < n`, while an invertible `n × n` matrix has rank `n`.

Source: https://math.stackexchange.com/questions/412904
-/

namespace OMA.S_mse_412904

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ), m < n → (B * A).det = 0 := by
  sorry

end OMA.S_mse_412904
