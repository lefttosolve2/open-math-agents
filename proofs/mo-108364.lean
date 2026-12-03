import OMAStatements.S_mo_108364
import Mathlib

open OMA.S_mo_108364


theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps h
  induction steps with
  | nil => simp
  | cons v vs ih =>
    have hv := h v (by simp)
    have ih' := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rcases hv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
