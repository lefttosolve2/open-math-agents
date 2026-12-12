import OMAStatements.S_mse_1644650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1644650.main := by
  intro a h
  have key : ∀ t : ℝ, t / Real.sqrt (t ^ 2 + 1) / Real.sqrt (1 - (t / Real.sqrt (t ^ 2 + 1)) ^ 2) = t := by
    intro t
    have hr : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 + 1 by positivity)
    have hne : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have e : 1 - (t / Real.sqrt (t ^ 2 + 1)) ^ 2 = (1 / Real.sqrt (t ^ 2 + 1)) ^ 2 := by
      rw [div_pow, div_pow, hr2, one_pow, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      ring
    rw [e, Real.sqrt_sq (by positivity), div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hr.ne']
  have hc : ContinuousAt (fun s : ℝ => s / Real.sqrt (1 - s ^ 2)) (1 / 2) := by
    apply ContinuousAt.div
    · exact continuousAt_id
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ => 1 - s ^ 2))).continuousAt
    · show Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 0
      rw [Real.sqrt_ne_zero']
      norm_num
  refine ⟨1 / 2 / Real.sqrt (1 - (1 / 2) ^ 2), ?_⟩
  have h2 := hc.tendsto.comp h
  exact h2.congr (fun n => key (a n))
