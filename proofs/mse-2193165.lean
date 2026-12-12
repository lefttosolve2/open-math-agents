import OMAStatements.S_mse_2193165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2193165.main := by
  intro k _
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [inv_pow, neg_div, one_div, div_eq_inv_mul]
