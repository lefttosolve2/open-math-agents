import OMAStatements.S_mo_280569

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_280569.main := by
  intro C _ _ D _ _ A F _ _ G _ _ adj hA
  have hW : (fun (X Y : C) (f : X ⟶ Y) => A (kernel f) ∧ A (cokernel f)) =
      (MorphismProperty.isomorphisms D).inverseImage F := by
    funext X Y f
    have : F.PreservesZeroMorphisms := inferInstance
    apply propext
    rw [hA, hA, (PreservesKernel.iso F f).isZero_iff, (PreservesCokernel.iso F f).isZero_iff,
      ← Preadditive.mono_iff_isZero_kernel, ← Preadditive.epi_iff_isZero_cokernel]
    show _ ↔ IsIso (F.map f)
    constructor
    · rintro ⟨h1, h2⟩
      exact isIso_of_mono_of_epi _
    · intro h
      exact ⟨inferInstance, inferInstance⟩
  rw [hW]
  exact adj.isLocalization
