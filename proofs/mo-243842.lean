import OMAStatements.S_mo_243842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243842.main := by
  intro R M _ _ _
  refine ⟨⟨M, Finsupp.linearCombination R id, fun m => ⟨Finsupp.single m 1, by simp⟩⟩, ?_⟩
  let P := CategoryTheory.Injective.under (ModuleCat.of R M)
  refine ⟨P, inferInstance, inferInstance, ?_, ?_⟩
  · exact (Module.injective_iff_injective_object R P).mpr (CategoryTheory.Injective.injective_under _)
  · refine ⟨(CategoryTheory.Injective.ι (ModuleCat.of R M)).hom, ?_⟩
    exact (ModuleCat.mono_iff_injective _).mp inferInstance

