import OMAStatements.S_mse_1769000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1769000.main := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_inv_nhdsGT_zero
  refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, pow_one]
  rw [neg_div, one_div, div_eq_inv_mul]
