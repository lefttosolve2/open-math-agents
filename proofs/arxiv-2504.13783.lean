import OMAStatements.S_arxiv_2504_13783
import Mathlib

/-!
The first claim is an identity of three linear forms, checked coordinate by coordinate. For the
second, the rows are independent because the determinant is `184 * 373248 ^ 3 ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_13783.main := by
  constructor
  · intro x y z
    have hmv : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (i : Fin 3),
        M.mulVec v i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
      intro M v i
      show ∑ j, M i j * v j = _
      rw [Fin.sum_univ_three]
    funext i
    rw [hmv]
    fin_cases i
    · show (373248 : ℂ) * (-(-2 * x + y - z) + 3 * ((-x + y) / 2) - 3 * ((-x - y) / 2)
          + 6 * x + 3 * z)
        = 8 * 373248 * x + 2 * 373248 * y + 4 * 373248 * z
      ring
    · show (373248 : ℂ) * (3 * (-2 * x + y - z) - 3 * ((-x + y) / 2) + 3 * ((-x - y) / 2)
          + 6 * x + 2 * y - 3 * z)
        = 0 * x + 2 * 373248 * y + -6 * 373248 * z
      ring
    · show (373248 : ℂ) * (5 * (-2 * x + y - z) + 3 * ((-x + y) / 2) + 3 * ((-x - y) / 2)
          + 3 * x - 4 * y + z)
        = -10 * 373248 * x + 373248 * y + -4 * 373248 * z
      ring
  · have hdet : OMA.S_arxiv_2504_13783.coefficientRows.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      show (8 * 373248 : ℂ) * (2 * 373248) * (-4 * 373248) - 8 * 373248 * (-6 * 373248) * 373248
          - 2 * 373248 * 0 * (-4 * 373248) + 2 * 373248 * (-6 * 373248) * (-10 * 373248)
          + 4 * 373248 * 0 * 373248 - 4 * 373248 * (2 * 373248) * (-10 * 373248) ≠ 0
      norm_num
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
    exact hdet
