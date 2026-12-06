import OMAStatements.S_mse_1282950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1282950.main := by
  have hc : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc 0 1) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have he := Real.exp_one_gt_d9
  have hmem : (2 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x * Real.exp x) 0) ((fun x : ℝ => x * Real.exp x) 1) := by
    constructor
    · show (0 : ℝ) * Real.exp 0 < 2
      norm_num
    · show (2 : ℝ) < 1 * Real.exp 1
      linarith
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo zero_le_one hc hmem
  exact ⟨c, hc1, hc2⟩
