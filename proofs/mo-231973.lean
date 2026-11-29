import OMAStatements.S_mo_231973

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B horth hdet
  let U := Q.transpose * B
  have hleft : (Q.transpose.submatrix Sum.inl id) * B = U.submatrix Sum.inl id := rfl
  have hright : Q.transpose * Q.submatrix id Sum.inr =
      (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ).submatrix id Sum.inr := by
    change (Q.transpose * Q).submatrix id Sum.inr = _
    rw [horth]
  have hblock : Q.transpose * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks (U.submatrix Sum.inl id) 0 (U.submatrix Sum.inr id) 1 := by
    rw [mul_fromCols, hright]
    ext i j
    cases i <;> cases j <;> simp [U, fromCols, fromBlocks, submatrix, Matrix.one_apply]
  calc
    _ = (Q.transpose * fromCols B (Q.submatrix id Sum.inr)).det := by
      rw [hleft, hblock, det_fromBlocks_zero₁₂, det_one, mul_one]
    _ = _ := by rw [det_mul, det_transpose, hdet, one_mul]
