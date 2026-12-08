import OMAStatements.S_mse_2397782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2397782.main := by
  have h35 : Filter.Tendsto (fun x : ℝ => (3 / 5 : ℝ) ^ x) Filter.atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
  have h15 : Filter.Tendsto (fun x : ℝ => (1 / 5 : ℝ) ^ x) Filter.atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
  have hlo := h15.const_mul (-2)
  rw [mul_zero] at hlo
  have key : ∀ x : ℝ, 0 ≤ x → (3 / 5 : ℝ) ^ x < 1 / 4 →
      -2 * (1 / 5 : ℝ) ^ x ≤ 1 / ((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x) ∧
      1 / ((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x) ≤ 0 := by
    intro x hx0 hx
    have hE : 0 < (5 : ℝ) ^ x := by positivity
    have h23 : (2 : ℝ) ^ x ≤ (3 : ℝ) ^ x := Real.rpow_le_rpow (by norm_num) (by norm_num) hx0
    have e3 : (3 / 5 : ℝ) ^ x = (3 : ℝ) ^ x / (5 : ℝ) ^ x := Real.div_rpow (by norm_num) (by norm_num) x
    rw [e3, div_lt_iff₀ hE] at hx
    have hDn : (2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x < 0 := by linarith
    have e1 : (1 / 5 : ℝ) ^ x = 1 / (5 : ℝ) ^ x := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    constructor
    · rw [e1]
      have h1 : 1 / (-((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x)) ≤ 1 / ((5 : ℝ) ^ x / 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have e4 : 1 / ((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x) = -(1 / (-((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x))) := by
        rw [div_neg, neg_neg]
      have e5 : 1 / ((5 : ℝ) ^ x / 2) = 2 * (1 / (5 : ℝ) ^ x) := by
        have hE' : (5 : ℝ) ^ x ≠ 0 := hE.ne'
        first
        | (field_simp; done)
        | (field_simp; ring)
      linarith
    · exact (one_div_neg.mpr hDn).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [h35.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), Filter.eventually_ge_atTop 0] with x hx hx0
    exact (key x hx0 hx).1
  · filter_upwards [h35.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), Filter.eventually_ge_atTop 0] with x hx hx0
    exact (key x hx0 hx).2
