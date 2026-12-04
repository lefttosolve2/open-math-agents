import OMAStatements.S_mo_360350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨LinearMap.pi (fun _ => LinearMap.id), LinearMap.proj 0, ?_⟩
  ext a
  simp
