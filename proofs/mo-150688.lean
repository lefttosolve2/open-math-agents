import OMAStatements.S_mo_150688
import Mathlib

-- The zero vector works: every entry is 0 and the sum is 0.

theorem OMA.solution : type_of% @OMA.S_mo_150688.main := by
  intro n c
  exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
