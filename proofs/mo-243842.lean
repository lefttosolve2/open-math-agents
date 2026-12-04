import OMAStatements.S_mo_243842

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243842.main := by
  intro R M _ _ _
  refine ⟨⟨M, Finsupp.linearCombination R id, Finsupp.linearCombination_id_surjective R M⟩, ?_⟩
  let X := ModuleCat.of R M
  let J := Injective.under X
  haveI : Injective (ModuleCat.of R J) := (inferInstance : Injective J)
  refine ⟨J, inferInstance, inferInstance, Module.injective_module_of_injective_object R J,
    (Injective.ι X).hom, ?_⟩
  exact (ModuleCat.mono_iff_injective _).mp (Injective.ι_mono X)
