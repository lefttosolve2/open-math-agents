import Mathlib

/-!
# Affine combinations of solutions of Ax = b are solutions

The question asks how to show that if `Ax = b` and `Ay = b` then `A((1-t)x + ty) = b` for all real `t`.
Formalized here: for a real matrix `A` and vectors `x, y, b` with `A x = b` and `A y = b`, `A ((1 - t) • x + t • y) = b`.

Source: https://math.stackexchange.com/questions/2703000
-/

namespace OMA.S_mse_2703000

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) (b : Fin m → ℝ) (t : ℝ), A.mulVec x = b → A.mulVec y = b → A.mulVec ((1 - t) • x + t • y) = b := by
  sorry

end OMA.S_mse_2703000
