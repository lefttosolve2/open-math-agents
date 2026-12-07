import OMAStatements.S_mse_4801132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4801132.main := by
  have hc : Continuous (fun x : ℝ => (1 - x) * Real.cos x - Real.sin x) := by fun_prop
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hmem : (0 : ℝ) ∈ Set.Ioo ((1 - 1) * Real.cos 1 - Real.sin 1) ((1 - 0) * Real.cos 0 - Real.sin 0) := by
    rw [Set.mem_Ioo]
    constructor <;> norm_num <;> linarith
  obtain ⟨x, ⟨hx0, hx1⟩, hfx⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn hmem
  exact ⟨x, hx0, hx1, sub_eq_zero.mp hfx⟩
