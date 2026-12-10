import OMAStatements.S_mo_486723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hη, h⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hη.continuousOn
  set r : ℝ := 1 / (2 * (|C| + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; nlinarith [abs_nonneg C]
  have hmem : ((r : ℂ) * 1) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [abs_of_pos hr0, hr1.le]
  have hb := hC _ hmem
  rw [h r hr0 hr1 1 (by simp)] at hb
  rw [norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hb
  have : 1 / r = 2 * (|C| + 1) := by rw [hr]; field_simp
  rw [this] at hb
  linarith [le_abs_self C, abs_nonneg C]
