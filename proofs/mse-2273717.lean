import OMAStatements.S_mse_2273717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2273717.main := by
  intro f hf h0 h1
  have hg : ContinuousOn (fun x => ‖f x‖) (Set.Icc 0 1) := hf.norm
  have hmem : (1 : ℝ) ∈ Set.Icc ‖f 0‖ ‖f 1‖ := by
    rw [h0, h1]
    norm_num
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg hmem
  exact ⟨c, hc, hfc⟩
