import Mathlib

/-!
# The matrix-vector product is linear

The question asks for a proof that the matrix-vector product `x ↦ A x` is linear.
Formalized here: for a real `m × n` matrix `A`, `A (x + y) = A x + A y` and `A (c x) = c (A x)`.

Source: https://math.stackexchange.com/questions/4178726
-/

namespace OMA.S_mse_4178726

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) (c : ℝ), A.mulVec (x + y) = A.mulVec x + A.mulVec y ∧ A.mulVec (c • x) = c • A.mulVec x := by
  sorry

end OMA.S_mse_4178726
