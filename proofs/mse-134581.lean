import OMAStatements.S_mse_134581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_134581.main := by
  have key : ∀ x : ℝ, 1 ≤ x → |Real.sqrt (x ^ 2 + x) - Real.sqrt (x ^ 2 - x) - 1| ≤ 1 / (2 * x) := by
    intro x hx
    have h1 : 0 ≤ x ^ 2 + x := by nlinarith
    have h2 : 0 ≤ x ^ 2 - x := by nlinarith
    have hAu : Real.sqrt (x ^ 2 + x) ≤ x + 1 / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hBu : Real.sqrt (x ^ 2 - x) ≤ x - 1 / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hA0 := Real.sqrt_nonneg (x ^ 2 + x)
    have hB0 := Real.sqrt_nonneg (x ^ 2 - x)
    have hA2 := Real.sq_sqrt h1
    have hB2 := Real.sq_sqrt h2
    generalize Real.sqrt (x ^ 2 + x) = A at hA0 hA2 hAu ⊢
    generalize Real.sqrt (x ^ 2 - x) = B at hB0 hB2 hBu ⊢
    have hP : (x + 1 / 2 - A) * x ≤ 1 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hAu) (by linarith : (0 : ℝ) ≤ 1 / 2 + A)]
    have hQ : (x - 1 / 2 - B) * x ≤ 1 / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hBu) (by linarith : (0 : ℝ) ≤ x - 1 + 2 * B)]
    have hP0 : 0 ≤ (x + 1 / 2 - A) * x := mul_nonneg (sub_nonneg.mpr hAu) (by linarith)
    have hQ0 : 0 ≤ (x - 1 / 2 - B) * x := mul_nonneg (sub_nonneg.mpr hBu) (by linarith)
    have hx0 : (0 : ℝ) < 2 * x := by linarith
    have e1 : (A - B - 1) * (2 * x) ≤ 1 := by nlinarith
    have e2 : -1 ≤ (A - B - 1) * (2 * x) := by nlinarith
    rw [abs_le]
    constructor
    · have h3 := (div_le_iff₀ hx0).mpr e2
      first
      | (rw [neg_div] at h3; exact h3)
      | linarith [neg_div (2 * x) (1 : ℝ)]
    · exact (le_div_iff₀ hx0).mpr e1
  have hd : Filter.Tendsto (fun x : ℝ => 1 / (2 * x)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop two_pos)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs]
  exact key x hx
