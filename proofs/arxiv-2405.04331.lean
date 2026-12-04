import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr : Y 1 1 = -Y 0 0 := by
    have : Y 0 0 + Y 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hY
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, rotTwo, rotFour, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace,
      Matrix.transpose_apply, Matrix.vecMul, dotProduct, htr]
  · linear_combination (Y 0 1 / 2) * h3
  · linear_combination (-Y 0 0 / 2) * h3
  · linear_combination (-Y 0 0 / 2) * h3
  · linear_combination (-Y 1 0 / 2) * h3
