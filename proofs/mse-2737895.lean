import OMAStatements.S_mse_2737895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2737895.main := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).add (hi.const_mul 10)).add ((hi.pow 2).const_mul 5)
  have e : (2 : ℝ) + 10 * 0 + 5 * 0 ^ 2 = 2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  first | (field_simp; ring) | field_simp
