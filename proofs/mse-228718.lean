import OMAStatements.S_mse_228718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_228718.main := by
  intro h
  have h1 := h (fun x => -|x|) (fun x => by simp [abs_neg, abs_abs]) 1
  norm_num at h1
