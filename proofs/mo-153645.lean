import OMAStatements.S_mo_153645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153645.main := by
  intro A B _ _ f
  constructor
  · intro h p _
    exact ⟨LocalizedModule.map_injective _ f h.1, LocalizedModule.map_surjective _ f h.2⟩
  · intro h
    exact bijective_of_localized_maximal f h
