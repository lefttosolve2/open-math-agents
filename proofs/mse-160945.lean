import OMAStatements.S_mse_160945
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_160945.main := by
  intro h
  have h1 := h ℤ (fun a b => -(a + b)) (fun a b => by show -(a + b) = -(b + a); ring) 1 0 0
  revert h1
  norm_num
