import Mathlib

/-!
# A symmetric matrix A and A⁵ have the same null space

The question: `A` is a symmetric `n × n` matrix; prove `A` and `A⁵` have the same null space. Real matrices; the null spaces are compared vector by vector. For symmetric `A`, `A²y = 0` gives `‖Ay‖² = yᵀA²y = 0`, so `Ay = 0`; applying this four times takes `A⁵x = 0` down to `Ax = 0`.

Source: https://math.stackexchange.com/questions/4831751
-/

namespace OMA.S_mse_4831751

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = A → ∀ x : Fin n → ℝ, A.mulVec x = 0 ↔ (A ^ 5).mulVec x = 0 := by
  sorry

end OMA.S_mse_4831751
