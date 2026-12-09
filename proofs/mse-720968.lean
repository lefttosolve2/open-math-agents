import OMAStatements.S_mse_720968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_720968.main := by
  have he := Real.tendsto_one_add_div_pow_exp 1
  have hinv := he.inv₀ (Real.exp_pos 1).ne'
  have h4 : Filter.Tendsto (fun n : ℕ => 4 - 2 / ((n : ℝ) + 1)) Filter.atTop (nhds 4) := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h
    exact h
  have hp := h4.mul hinv
  rw [← div_eq_mul_inv] at hp
  refine hp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  beta_reduce
  have e : (1 + 1 / (n : ℝ)) ^ n = ((n : ℝ) + 1) ^ n / (n : ℝ) ^ n := by
    rw [← div_pow]
    congr 1
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e, inv_div, pow_add]
  first
  | (field_simp; ring)
  | (field_simp; done)
