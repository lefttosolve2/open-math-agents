import OMAStatements.S_mse_31541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_31541.main := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 + x ^ 2 + 1 - x) (Set.Icc (-2) 0) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 + x ^ 2 + 1 - x) (-2))
      ((fun x : ℝ => x ^ 3 + x ^ 2 + 1 - x) 0) := by norm_num
  obtain ⟨c, _, hc0⟩ := intermediate_value_Icc (by norm_num) hc h0
  have hc' : c ^ 3 + c ^ 2 + 1 - c = 0 := hc0
  exact ⟨c, by linarith⟩
