import OMAStatements.S_mo_108465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108465.main := by
  intro K L _ _ _ _ _
  refine ⟨fun F => ?_, fun H => ?_⟩
  · exact IsGalois.fixedField_fixingSubgroup F
  · exact IntermediateField.fixingSubgroup_fixedField H
