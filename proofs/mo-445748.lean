import OMAStatements.S_mo_445748
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  subst hdiv
  refine ⟨hne, ?_, ?_⟩
  · rw [← ht]; abel
  · rintro rfl; simp at hne
