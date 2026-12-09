import OMAStatements.S_mse_88567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_88567.main := by
  have hc : Continuous (fun x : ℝ => x ^ 10000 + x ^ 100 - 1) := by fun_prop
  have hm : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 10000 + x ^ 100 - 1) 0)
      ((fun x : ℝ => x ^ 10000 + x ^ 100 - 1) 1) := by
    constructor <;> norm_num
  obtain ⟨c, ⟨hc0, hc1⟩, hfc⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn hm
  exact ⟨c, hc0, hc1, hfc⟩
