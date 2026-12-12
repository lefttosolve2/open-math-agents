import OMAStatements.S_mse_2948504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2948504.main := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Filter.Tendsto (fun n : ℕ => (5 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0))
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn' : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn
  have e : (2 * (n : ℝ) + Real.sin n) / ((n : ℝ) + 2) - 2 = (Real.sin n - 4) / ((n : ℝ) + 2) := by
    rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn']
    ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have h1 := Real.sin_le_one (n : ℝ)
  have h2 := Real.neg_one_le_sin (n : ℝ)
  rw [abs_le]
  constructor <;> linarith
