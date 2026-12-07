import OMAStatements.S_mse_3530696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3530696.main := by
  intro f hf _ hint
  have hP : Continuous (fun c : ℝ => ∫ t in (0 : ℝ)..c, f t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hcont : Continuous (fun c : ℝ => (∫ t in (0 : ℝ)..c, f t) - c + 1 / 2) :=
    (hP.sub continuous_id).add continuous_const
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun c : ℝ => (∫ t in (0 : ℝ)..c, f t) - c + 1 / 2) 1) ((fun c : ℝ => (∫ t in (0 : ℝ)..c, f t) - c + 1 / 2) 0) := by
    simp only [intervalIntegral.integral_same, hint]
    constructor <;> norm_num
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo' zero_le_one hcont.continuousOn hmem
  refine ⟨c, hc, ?_⟩
  simp only at hgc
  linarith
