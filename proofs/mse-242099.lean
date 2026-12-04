import OMAStatements.S_mse_242099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_242099.main := by
  intro H
  have e := H Bool Unit Unit (fun _ => ()) (fun _ => true) (fun _ => false) rfl
  simpa using congrFun e ()
