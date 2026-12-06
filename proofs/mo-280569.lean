import OMAStatements.S_mo_280569

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_280569.main := by
  intro C _ _ D _ _ A F _ _ G _ _ adj hA
  have hW : (fun _ _ f => A (kernel f) ∧ A (cokernel f)) =
      (MorphismProperty.isomorphisms D).inverseImage F := by
    refine MorphismProperty.ext _ _ fun X Y f => ?_
    change (A (kernel f) ∧ A (cokernel f)) ↔ IsIso (F.map f)
    rw [hA, hA, (PreservesKernel.iso F f).isZero_iff, (PreservesCokernel.iso F f).isZero_iff,
      ← Preadditive.mono_iff_isZero_kernel, ← Preadditive.epi_iff_isZero_cokernel,
      ← isIso_iff_mono_and_epi]
  rw [hW]
  exact adj.isLocalization
