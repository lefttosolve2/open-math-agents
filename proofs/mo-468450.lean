import OMAStatements.S_mo_468450
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C inst X Y g hg
  refine ⟨g X (𝟙 X), ?_, ?_⟩
  · intro Z h
    simpa using hg h (𝟙 X)
  · intro f hf
    simpa using (hf X (𝟙 X)).symm
