import OMAStatements.S_arxiv_2303_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _hn
  constructor
  · show OMA.S_arxiv_2303_09708.A n * (OMA.S_arxiv_2303_09708.C * OMA.S_arxiv_2303_09708.R)
      = (OMA.S_arxiv_2303_09708.C * OMA.S_arxiv_2303_09708.R) * OMA.S_arxiv_2303_09708.A n
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_arxiv_2303_09708.A,
        OMA.S_arxiv_2303_09708.C, OMA.S_arxiv_2303_09708.R] <;> ring
  · ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        OMA.S_arxiv_2303_09708.A, OMA.S_arxiv_2303_09708.C, OMA.S_arxiv_2303_09708.R] <;> ring
