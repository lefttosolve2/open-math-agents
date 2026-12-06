import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y h
  have hdiag : Y 1 1 = -Y 0 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    linarith
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, rotTwo, rotFour, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.one_apply,
      Fin.sum_univ_two, hdiag, Matrix.vecMul, dotProduct] <;> ring_nf <;> rw [hs] <;> ring
