import OMAStatements.S_mo_297758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]
