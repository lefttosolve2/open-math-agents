import OMAStatements.S_mse_4328056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4328056.main := by
  intro h
  have := h (fun _ => True) (fun x => x = 0) 0 (fun _ => rfl) (fun _ => trivial) 1
  exact Nat.one_ne_zero this
