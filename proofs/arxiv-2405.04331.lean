import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331

namespace OMA.P_arxiv_2405_04331
end OMA.P_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hY' : Y 0 0 + Y 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hY
  have hY1 : Y 1 1 = - Y 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, rotTwo, rotFour, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, hY1, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp only [h3] <;> ring
