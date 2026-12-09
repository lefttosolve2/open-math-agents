import OMAStatements.S_mo_250339
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hb0 : 0 < b := by linarith
  have hr : 0 < (1 / b) := by positivity
  have hr1 : (1 / b) < 1 := by rw [div_lt_one hb0]; exact hb
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
  · filter_upwards with i; positivity
  · have h2 : Filter.Tendsto (fun i : ℕ => (1 / b) ^ (2 ^ i)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp
        (Filter.tendsto_atTop_mono (fun i => (Nat.lt_two_pow_self).le) Filter.tendsto_id : Filter.Tendsto (fun i : ℕ => 2 ^ i) Filter.atTop Filter.atTop)
    have h3 := h2.const_mul a
    simp only [mul_zero] at h3
    refine h3.congr (fun i => ?_)
    have hne : (a ^ i * (1 / b) ^ 2 ^ i) ≠ 0 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have : (1 / b) ^ 2 ^ (i + 1) = ((1 / b) ^ 2 ^ i) ^ 2 := by rw [pow_succ, pow_mul]
    rw [this, eq_div_iff hne]; ring