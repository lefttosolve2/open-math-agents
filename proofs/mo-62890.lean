import OMAStatements.S_mo_62890
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62890.main) := by
  intro h
  exact h 3 le_rfl (fun _ => 0) (by decide) ⟨fun _ => 0, fun i => by simp⟩
