import OMAStatements.S_arxiv_2405_04331
import Mathlib

open OMA.S_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := by
    exact Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_arxiv_2405_04331.J, OMA.S_arxiv_2405_04331.rotTwo,
      OMA.S_arxiv_2405_04331.rotFour, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.vecMul,
      Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two] at hY ⊢
    <;> ring_nf at hY ⊢
    <;> rw [hs] at *
    <;> nlinarith
