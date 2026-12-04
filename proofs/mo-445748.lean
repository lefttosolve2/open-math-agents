import OMAStatements.S_mo_445748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  subst hdiv
  refine ⟨hne, ?_, ?_⟩
  · have e : y + y + y + y = y + y + (y + y) := by abel
    rw [e]
    exact ht
  · intro h
    apply hne
    rw [h]
    simp
