import OMAStatements.S_mse_1419594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1419594.main := by
  have key : ∀ x : ℝ, 1 ≤ x → 0 ≤ 2 * x ^ 2 + 1 - 2 * x * Real.sqrt (x ^ 2 + 1) ∧
      2 * x ^ 2 + 1 - 2 * x * Real.sqrt (x ^ 2 + 1) ≤ 1 / x := by
    intro x hx
    have hs0 := Real.sqrt_nonneg (x ^ 2 + 1)
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 1 by positivity)
    have e : (2 * x ^ 2 + 1 - 2 * x * Real.sqrt (x ^ 2 + 1)) *
        (2 * x ^ 2 + 1 + 2 * x * Real.sqrt (x ^ 2 + 1)) = 1 := by
      linear_combination (-4 * x ^ 2) * hs
    have hB : x ≤ 2 * x ^ 2 + 1 + 2 * x * Real.sqrt (x ^ 2 + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) hs0]
    have hA : 0 ≤ 2 * x ^ 2 + 1 - 2 * x * Real.sqrt (x ^ 2 + 1) := by nlinarith
    refine ⟨hA, ?_⟩
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hB)]
  have hg : Filter.Tendsto (fun x : ℝ => 1 / 2 - 1 / x) Filter.atTop (nhds (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have := (key x hx).2
    have h0 : 0 ≤ 1 / x := one_div_nonneg.mpr (by linarith)
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have := (key x hx).1
    nlinarith
