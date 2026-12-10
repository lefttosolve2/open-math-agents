import OMAStatements.S_mo_441037
import Mathlib

open OMA.S_mo_441037 

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441037.main) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => one_pos) (fun t => by simp) 0
  simp at this
