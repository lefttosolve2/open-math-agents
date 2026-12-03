import OMAStatements.S_arxiv_2405_04331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag] at hY ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_arxiv_2405_04331.J,
      OMA.S_arxiv_2405_04331.rotTwo, OMA.S_arxiv_2405_04331.rotFour, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp only [h3] <;> ring_nf <;> linarith
