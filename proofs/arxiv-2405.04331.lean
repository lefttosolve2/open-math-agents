import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hY' : Y 1 1 = -Y 0 0 := by
    rw [Matrix.trace_fin_two] at hY; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, rotTwo, rotFour, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.transpose_apply, hY', Matrix.vecMul, dotProduct] <;> ring_nf <;> simp only [h3] <;>
    ring_nf
