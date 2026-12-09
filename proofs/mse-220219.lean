import OMAStatements.S_mse_220219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_220219.main := by
  have hp : Filter.Tendsto (fun x : ℝ => x + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id
  have hm : Filter.Tendsto (fun x : ℝ => x - 1) Filter.atTop Filter.atTop :=
    Filter.Tendsto.congr (fun x => (sub_eq_add_neg x 1).symm)
      (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id)
  have hlo : Filter.Tendsto (fun x : ℝ => 2 - 2 / (x + 1)) Filter.atTop (nhds 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hp)
    rw [sub_zero] at h
    exact h
  have hhi : Filter.Tendsto (fun x : ℝ => 2 + 2 / (x - 1)) Filter.atTop (nhds 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hm)
    rw [add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have h1 : (0 : ℝ) < x - 1 := by linarith
    have h2 : (0 : ℝ) < x + 1 := by linarith
    have h1' : x - 1 ≠ 0 := h1.ne'
    have h2' : x + 1 ≠ 0 := h2.ne'
    have hq : 0 < (x - 1) / (x + 1) := div_pos h1 h2
    have hl := Real.log_le_sub_one_of_pos hq
    have e : Real.log ((x + 1) / (x - 1)) = -Real.log ((x - 1) / (x + 1)) := by
      rw [← Real.log_inv, inv_div]
    have e2 : (x - 1) / (x + 1) - 1 = -(2 / (x + 1)) := by
      first
      | (field_simp; ring)
      | (field_simp; done)
    have h3 : 2 / (x + 1) ≤ Real.log ((x + 1) / (x - 1)) := by
      rw [e]
      linarith
    have h4 : x * (2 / (x + 1)) ≤ x * Real.log ((x + 1) / (x - 1)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have e3 : x * (2 / (x + 1)) = 2 - 2 / (x + 1) := by
      first
      | (field_simp; ring)
      | (field_simp; done)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have h1 : (0 : ℝ) < x - 1 := by linarith
    have h2 : (0 : ℝ) < x + 1 := by linarith
    have h1' : x - 1 ≠ 0 := h1.ne'
    have hq : 0 < (x + 1) / (x - 1) := div_pos h2 h1
    have hl := Real.log_le_sub_one_of_pos hq
    have e2 : (x + 1) / (x - 1) - 1 = 2 / (x - 1) := by
      first
      | (field_simp; ring)
      | (field_simp; done)
    have h4 : x * Real.log ((x + 1) / (x - 1)) ≤ x * (2 / (x - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : x * (2 / (x - 1)) = 2 + 2 / (x - 1) := by
      first
      | (field_simp; ring)
      | (field_simp; done)
    linarith
