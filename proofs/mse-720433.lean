import OMAStatements.S_mse_720433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_720433.main := by
  intro h
  have h13 := h 13 (by norm_num)
  have e : primorial 13 = 30030 := by
    first | decide | rfl | norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  rw [e] at h13
  norm_num at h13
