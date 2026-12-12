import OMAStatements.S_mo_108465

open OMA.S_mo_108465


theorem OMA.solution : type_of% @OMA.S_mo_108465.main := by
  intro K L _ _ _ _ _
  exact ⟨fun F => IsGalois.fixedField_fixingSubgroup F,
    fun H => IntermediateField.fixingSubgroup_fixedField H⟩
