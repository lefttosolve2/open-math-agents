import OMAStatements.S_mse_1002719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1002719.main := by
  intro h
  have h1 := h (fun x => -x) (by funext x; simp)
  have h2 := congrFun h1 1
  norm_num at h2
