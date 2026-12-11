import Mathlib

/-!
# det [[−bc, b²+bc, c²+bc], [a²+ac, −ac, c²+ac], [a²+ab, b²+ab, −ab]] = (ab+bc+ca)³

The question: show that the determinant of the matrix with rows `(−bc, b²+bc, c²+bc)`, `(a²+ac, −ac, c²+ac)`, `(a²+ab, b²+ab, −ab)` equals `(ab + bc + ca)³`. Stated for real `a, b, c`; the cofactor expansion is a polynomial identity.

Source: https://math.stackexchange.com/questions/2016733
-/

namespace OMA.S_mse_2016733

theorem main : ∀ a b c : ℝ, Matrix.det (!![-(b * c), b ^ 2 + b * c, c ^ 2 + b * c; a ^ 2 + a * c, -(a * c), c ^ 2 + a * c; a ^ 2 + a * b, b ^ 2 + a * b, -(a * b)] : Matrix (Fin 3) (Fin 3) ℝ) = (a * b + b * c + c * a) ^ 3 := by
  sorry

end OMA.S_mse_2016733
