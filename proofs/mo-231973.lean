import OMAStatements.S_mo_231973
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQ hdet
  have hM : Q.transpose * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks ((Q.transpose.submatrix Sum.inl id) * B) 0
        ((Q.transpose.submatrix Sum.inr id) * B) 1 := by
    ext i j
    have h := fun a b => congrFun (congrFun hQ a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks, h, Matrix.one_apply]
  have h1 : Q.transpose.det = 1 := by rw [Matrix.det_transpose, hdet]
  have := congrArg Matrix.det hM
  rw [Matrix.det_mul, h1, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at this
  exact this.symm
