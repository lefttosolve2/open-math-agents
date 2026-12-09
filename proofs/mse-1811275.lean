import OMAStatements.S_mse_1811275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1811275.main := by
  intro h
  obtain ⟨y, hy⟩ := h Bool (fun b => b = true) (fun _ => False)
    ⟨true, fun hall => Bool.false_ne_true (hall false)⟩ true rfl
  exact hy
