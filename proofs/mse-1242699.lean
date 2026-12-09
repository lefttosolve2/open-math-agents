import OMAStatements.S_mse_1242699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1242699.main := by
  intro n
  apply IsUnit.pow
  refine IsUnit.of_mul_eq_one (⟨3, -2⟩ : Zsqrtd 2) ?_
  ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]
