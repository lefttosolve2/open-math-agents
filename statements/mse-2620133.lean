import Mathlib

/-!
# AB is not invertible when A is m×n, B is n×m and m > n

The question: for an `m × n` matrix `A` and an `n × m` matrix `B` with `m > n`, prove that `AB` is not invertible. Real entries are used. The rank of `AB` is at most the rank of `B`, which is at most `n < m`, while an invertible `m × m` matrix has rank `m`.

Source: https://math.stackexchange.com/questions/2620133
-/

namespace OMA.S_mse_2620133

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ), n < m → ¬ IsUnit (A * B) := by
  sorry

end OMA.S_mse_2620133
