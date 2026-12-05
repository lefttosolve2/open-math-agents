import Mathlib

/-!
# If BA = I, then Ax = b has at most one solution

The question: show that when `BA = I`, the solution of `Ax = b` is unique. Formalized for real matrices `A` (`m × n`) and `B` (`n × m`): any two solutions `x, y` agree, since `x = BAx = Bb = BAy = y`.

Source: https://math.stackexchange.com/questions/509380
-/

namespace OMA.S_mse_509380

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x y : Fin n → ℝ), B * A = 1 → Matrix.mulVec A x = b → Matrix.mulVec A y = b → x = y := by
  sorry

end OMA.S_mse_509380
