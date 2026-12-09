import OMAStatements.S_mse_4249690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4249690.main := by
  intro a h
  have h1 : Filter.Tendsto (fun n => a n ^ 2 - 2) Filter.atTop (nhds ((2 : ℝ) ^ 2 - 2)) := (h.pow 2).sub_const 2
  have h2 := h1.inv₀ (by norm_num)
  have e : ((2 : ℝ) ^ 2 - 2)⁻¹ = 2⁻¹ := by norm_num
  rw [e] at h2
  simpa only [one_div] using h2
