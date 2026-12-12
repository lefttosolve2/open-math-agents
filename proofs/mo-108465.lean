import OMAStatements.S_mo_108465

/-!
Proof. Both halves are the Galois correspondence in Mathlib: for a finite Galois extension the fixed field of
the fixing subgroup of an intermediate field is that field (`IsGalois.fixedField_fixingSubgroup`), and for a
finite extension the fixing subgroup of the fixed field of a subgroup is that subgroup
(`IntermediateField.fixingSubgroup_fixedField`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_108465.main := by
  intro K L _ _ _ _ _
  exact ⟨fun F => IsGalois.fixedField_fixingSubgroup F,
    fun H => IntermediateField.fixingSubgroup_fixedField H⟩
