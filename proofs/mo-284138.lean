import OMAStatements.S_mo_284138

open CategoryTheory HomologicalComplex OMA.S_mo_284138

open scoped CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_284138.main := by
  intro C D f hf degrees hfd hsupport
  let s (i : ℤ) : C.homology i ⟶ C.cycles i := Projective.factorThru (𝟙 (C.homology i)) (C.homologyπ i)
  have hs (i : ℤ) : CategoryStruct.comp (s i) (C.homologyπ i) = 𝟙 _ := Projective.factorThru_comp _ _
  have hmono (i : ℤ) : Mono (s i) := by
    constructor
    intro Z a b hab
    rw [← Category.comp_id a, ← Category.comp_id b, ← hs i, ← Category.assoc,
      hab, Category.assoc]
  let g : representatives C ⟶ C := {
    f := fun i ↦ s i ≫ C.iCycles i
    comm' := by intro i j _; simp [representatives] }
  have hg : QuasiIso g := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let K := representatives C
    haveI : IsIso (K.iCycles i) := K.isIso_iCycles i _ rfl rfl
    haveI : IsIso (K.homologyπ i) := K.isIso_homologyπ _ i rfl rfl
    have hcycle : cyclesMap g i = K.iCycles i ≫ s i := by
      apply (cancel_mono (C.iCycles i)).1
      rw [cyclesMap_i]
      exact (Category.assoc (K.iCycles i) (s i) (C.iCycles i)).symm
    have hh : CategoryStruct.comp (K.homologyπ i) (homologyMap g i) = K.iCycles i := by
      rw [homologyπ_naturality, hcycle]
      exact (Category.assoc (K.iCycles i) (s i) (C.homologyπ i)).trans
        ((congrArg (fun t ↦ CategoryStruct.comp (K.iCycles i) t) (hs i)).trans
          (Category.comp_id (K.iCycles i)))
    haveI : IsIso (K.homologyπ i ≫ homologyMap g i) := by
      change IsIso (CategoryStruct.comp (K.homologyπ i) (homologyMap g i))
      rw [hh]
      exact K.isIso_iCycles i _ rfl rfl
    exact IsIso.of_isIso_comp_left (K.homologyπ i) (homologyMap g i)
  haveI (i : ℤ) : FiniteDimensional ℝ (D.X i) := hfd i
  let emb (i : ℤ) := (isoOfQuasiIsoAt f i).hom ≫
    Projective.factorThru (𝟙 (D.homology i)) (D.homologyπ i) ≫ D.iCycles i
  have hinj (i : ℤ) : Function.Injective (emb i) := by
    refine (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance |>.comp
      (Function.Injective.comp ?_ ((ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono (isoOfQuasiIsoAt f i).hom)))
    apply Function.LeftInverse.injective (g := D.homologyπ i)
    intro a
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (Projective.factorThru_comp (𝟙 (D.homology i)) (D.homologyπ i))) a
  refine ⟨g, hg, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · change Mono (s i ≫ C.iCycles i)
    infer_instance
  · exact ⟨FiniteDimensional.of_injective (emb i).hom (hinj i),
      LinearMap.finrank_le_finrank_of_injective (hinj i)⟩
  · haveI := hsupport i hi
    exact (hinj i).subsingleton
