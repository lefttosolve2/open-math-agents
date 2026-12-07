import Mathlib

/-!
# For A of size (n + 1) × n and B of size n × (n + 1), det(AB − I) + det(BA − I) = 0

The question: for `A` a `3 × 2` matrix and `B` a `2 × 3` matrix, prove `|AB − I| + |BA − I| = 0`; the asker mentions the `n × (n − 1)` case too, and the statement covers every size `(n + 1) × n`. `det(I − AB) = det(I − BA)`, and the two signs `(−1)ⁿ⁺¹` and `(−1)ⁿ` cancel.

Source: https://math.stackexchange.com/questions/4044094
-/

namespace OMA.S_mse_4044094

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (B : Matrix (Fin n) (Fin (n + 1)) ℝ), (A * B - 1).det + (B * A - 1).det = 0 := by
  sorry

end OMA.S_mse_4044094
