import OMAStatements.S_mo_273665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  cases i with
  | zero => exact ⟨M, ⟨F.rightDerivedZeroIsoSelf.app M⟩⟩
  | succ n =>
    obtain ⟨Z, hZ⟩ := CategoryTheory.Limits.HasZeroObject.zero (C := A)
    exact ⟨Z, ⟨CategoryTheory.Limits.IsZero.iso
      (F.isZero_rightDerived_obj_injective_succ n M) (F.map_isZero hZ)⟩⟩
