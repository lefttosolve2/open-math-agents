import OMAStatements.S_mse_1040477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1040477.main := by
  intro c hc
  have key : ∀ x : ℝ, 0 < x → 0 ≤ Real.sqrt (x ^ 2 + c) - x ∧ Real.sqrt (x ^ 2 + c) - x ≤ c / x := by
    intro x hx
    have hs : Real.sqrt (x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ Real.sqrt (x ^ 2 + c) := Real.sqrt_nonneg _
    have hge : x ≤ Real.sqrt (x ^ 2 + c) := by nlinarith
    refine ⟨sub_nonneg.mpr hge, ?_⟩
    rw [le_div_iff₀ hx]
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) hs0]
  refine squeeze_zero' (g := fun x : ℝ => c / x) ?_ ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx using (key x hx).1
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx using (key x hx).2
  · exact tendsto_const_nhds.div_atTop Filter.tendsto_id
