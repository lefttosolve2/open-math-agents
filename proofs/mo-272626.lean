import OMAStatements.S_mo_272626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by

  refine ⟨fun V _ H e => ?_, ∅, {∅}, ?_, ?_⟩
  · ext v
    exact Iff.rfl
  · exact fun h => Finset.singleton_ne_empty _ h.symm
  · ext a b
    simp [OMA.S_mo_272626.twoSection]
