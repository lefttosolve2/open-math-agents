import OMAStatements.S_mse_3767178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3767178.main := by
  have hc : ContinuousAt (fun x : ℝ => (4 : ℝ) ^ x / (3 : ℝ) ^ x) 0 :=
    (Real.continuousAt_const_rpow (by norm_num)).div (Real.continuousAt_const_rpow (by norm_num)) (by norm_num)
  have h := hc.tendsto
  simp only [Real.rpow_zero, div_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  have hl : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h3 : (3 : ℝ) ^ x ≠ 1 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    intro he
    rw [Real.exp_eq_one_iff] at he
    exact hx0 ((mul_eq_zero.mp he).resolve_left hl)
  have h3p : (0 : ℝ) < (3 : ℝ) ^ x := by positivity
  have e12 : (12 : ℝ) ^ x = (4 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have e9 : (9 : ℝ) ^ x = (3 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  show (4 : ℝ) ^ x / (3 : ℝ) ^ x = ((12 : ℝ) ^ x - (4 : ℝ) ^ x) / ((9 : ℝ) ^ x - (3 : ℝ) ^ x)
  rw [e12, e9]
  have hd : (3 : ℝ) ^ x * (3 : ℝ) ^ x - (3 : ℝ) ^ x ≠ 0 := by
    rw [show (3 : ℝ) ^ x * (3 : ℝ) ^ x - (3 : ℝ) ^ x = (3 : ℝ) ^ x * ((3 : ℝ) ^ x - 1) by ring]
    exact mul_ne_zero h3p.ne' (sub_ne_zero.mpr h3)
  rw [div_eq_div_iff h3p.ne' hd]
  ring
