import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  rw [Matrix.trace_fin_two] at hY
  have hy : Y 1 1 = -Y 0 0 := by linarith
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, rotTwo, rotFour, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecMul, dotProduct, hy] <;>
    ring_nf <;> simp only [hs] <;> ring
