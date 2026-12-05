import OMAStatements.S_mo_284138
import Mathlib
open CategoryTheory OMA.S_mo_284138
theorem OMA.solution : type_of% @OMA.S_mo_284138.main := by
  intro C D f hf degrees hfin hsub
  let s i := Projective.factorThru (𝟙 _) (C.homologyπ i)
  have hs i : s i ≫ C.homologyπ i = 𝟙 _ := Projective.factorThru_comp _ _
  let g : representatives C ⟶ C := { f := fun i => s i ≫ C.iCycles i, comm' := fun i j _ => by simp [representatives] }
  have e i : C.homology i ≃ₗ[ℝ] D.homology i := (isoOfQuasiIsoAt f i).toLinearEquiv
  have inj i := (ModuleCat.mono_iff_injective (D.iCycles i)).1 inferInstance
  have sur i := (ModuleCat.epi_iff_surjective (D.homologyπ i)).1 inferInstance
  refine ⟨g, (quasiIso_iff _).2 fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_, fun i => @mono_comp _ _ _ _ _ _ (mono_of_mono_fac (hs i)) _ _, fun i => ?_, fun i hi => ?_⟩
  · have h1 : IsIso ((representatives C).iCycles i) := ShortComplex.isIso_iCycles (S := (representatives C).sc i) rfl
    have : IsIso ((representatives C).homologyπ i) := ShortComplex.isIso_homologyπ (S := (representatives C).sc i) rfl
    let si : (representatives C).X i ⟶ C.cycles i := s i
    have E : (representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i = (representatives C).iCycles i := by
      rw [HomologicalComplex.homologyπ_naturality g i, show HomologicalComplex.cyclesMap g i = (representatives C).iCycles i ≫ si by rw [← cancel_mono (C.iCycles i), HomologicalComplex.cyclesMap_i g i]; exact (Category.assoc _ _ _).symm, Category.assoc, show si ≫ C.homologyπ i = 𝟙 _ from hs i]; exact Category.comp_id _
    have : IsIso ((representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i) := by rw [E]; exact h1
    exact IsIso.of_isIso_comp_left ((representatives C).homologyπ i) _
  · have := hfin i
    have := FiniteDimensional.of_injective _ (inj i)
    have := Module.Finite.of_surjective _ (sur i)
    exact ⟨(e i).symm.finiteDimensional, (e i).finrank_eq.le.trans ((LinearMap.finrank_le_finrank_of_surjective (sur i)).trans (LinearMap.finrank_le_finrank_of_injective (inj i)))⟩
  · have := hsub i hi
    have := (inj i).subsingleton
    have := (sur i).subsingleton
    exact (e i).injective.subsingleton
