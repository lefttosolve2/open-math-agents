import OMAStatements.S_mo_256923

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_256923.main := by
  intro R S M _ _ _ _ _ _
  constructor
  · rintro ⟨hfp, hf⟩
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hfp, hf⟩
    refine ⟨?_, Module.Flat.of_flat_tensorProduct R M S⟩
    have : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
    obtain ⟨n, f, hsurj⟩ := Module.Finite.exists_fin' R M
    apply Module.finitePresentation_of_free_of_surjective f hsurj
    have hfin : Module.Finite S (S ⊗[R] (Fin n → R)) := inferInstance
    have hk := Module.FinitePresentation.fg_ker (f.baseChange S)
      (LinearMap.baseChange_surjective S hsurj)
    have hex : Function.Exact ((LinearMap.ker f).subtype.baseChange S) (f.baseChange S) :=
      lTensor_exact S f.exact_subtype_ker_map hsurj
    have hinj : Function.Injective ((LinearMap.ker f).subtype.baseChange S) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    rw [LinearMap.exact_iff] at hex
    have hr : Module.Finite S (LinearMap.range ((LinearMap.ker f).subtype.baseChange S)) :=
      Module.Finite.of_fg (hex ▸ hk)
    have hbase : Module.Finite S (S ⊗[R] LinearMap.ker f) :=
      Module.Finite.equiv (LinearEquiv.ofInjective _ hinj).symm
    exact Module.Finite.iff_fg.mp (Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S)
