import Mathlib

/-!
# A 3×3 determinant in a, b, c, d, e, f vanishes

The question: for real `a, b, c, d, e, f`, prove that the determinant with rows `((a+b)de − (d+e)ab, de − ab, a+b−d−e)`, `((b+c)ef − (e+f)bc, ef − bc, b+c−e−f)`, `((c+d)fa − (f+a)cd, fa − cd, c+d−f−a)` is `0`. The proof expands the determinant.

Source: https://math.stackexchange.com/questions/2649449
-/

namespace OMA.S_mse_2649449

theorem main : ∀ a b c d e f : ℝ, Matrix.det !![(a + b) * d * e - (d + e) * a * b, d * e - a * b, a + b - d - e; (b + c) * e * f - (e + f) * b * c, e * f - b * c, b + c - e - f; (c + d) * f * a - (f + a) * c * d, f * a - c * d, c + d - f - a] = 0 := by
  sorry

end OMA.S_mse_2649449
