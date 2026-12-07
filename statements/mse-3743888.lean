import Mathlib

/-!
# For real orthogonal A, B with det A + det B = 0, det(A + B) = 0

The question: `A` and `B` are real orthogonal matrices of the same order with `|A| + |B| = 0`; prove `|A + B| = 0`. Orthogonal is stated as `AᵀA = I`. `A(Aᵀ + Bᵀ)B = B + A`, so `|A + B| = |A||A + B||B| = −|A|²|A + B| = −|A + B|`.

Source: https://math.stackexchange.com/questions/3743888
-/

namespace OMA.S_mse_3743888

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.transpose * A = 1 → B.transpose * B = 1 → A.det + B.det = 0 → (A + B).det = 0 := by
  sorry

end OMA.S_mse_3743888
