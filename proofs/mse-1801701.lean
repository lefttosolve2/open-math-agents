import OMAStatements.S_mse_1801701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1801701.main := by
  have h : Continuous (fun x : ℝ => 4 * x ^ 2 - 1) := by fun_prop
  have h2 := h.tendsto 2
  first
    | (norm_num at h2; exact h2)
    | (convert h2 using 2; norm_num)
