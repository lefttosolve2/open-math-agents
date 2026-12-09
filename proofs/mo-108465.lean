import OMAStatements.S_mo_108465
import Mathlib.Tactic

/-!
# Proof for MO 108465 (Fundamental theorem of Galois theory)

For a finite Galois extension `L / K`, `IntermediateField.fixedField` and
`IntermediateField.fixingSubgroup` are mutually inverse by `IsGalois.fixedField_fixingSubgroup`
and `IntermediateField.fixingSubgroup_fixedField`.
-/

/-- Proves `OMA.S_mo_108465.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_108465.main := by
  intro K L _ _ _ _ _
  refine ⟨?_, ?_⟩
  · intro F
    exact IsGalois.fixedField_fixingSubgroup F
  · intro H
    exact IntermediateField.fixingSubgroup_fixedField H
