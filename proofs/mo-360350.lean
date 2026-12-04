import OMAStatements.S_mo_360350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  exact ⟨LinearMap.single A (fun _ => A) 0, LinearMap.proj 0, by ext; simp⟩
