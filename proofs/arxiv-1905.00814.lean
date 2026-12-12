import OMAStatements.S_arxiv_1905_00814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00814.main := by
  intro J
  rw [Matrix.det_fin_two, Complex.sq_norm, Complex.sq_norm]
  simp only [OMA.S_arxiv_1905_00814.complexColumn, Complex.normSq_apply, Complex.div_re,
    Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num
  ring
