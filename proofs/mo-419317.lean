import OMAStatements.S_mo_419317

open CategoryTheory HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  let u (i : ι) : K.X i ⟶ K.homology i :=
    Injective.factorThru (K.homologyπ i) (K.iCycles i)
  let s (i : ι) : L.homology i ⟶ L.cycles i :=
    Projective.factorThru (𝟙 _) (L.homologyπ i)
  have hu (i : ι) : K.iCycles i ≫ u i = K.homologyπ i :=
    Injective.comp_factorThru _ _
  have hs (i : ι) : s i ≫ L.homologyπ i = 𝟙 _ :=
    Projective.factorThru_comp _ _
  have hd (i j : ι) : K.d i j ≫ u j = 0 := by
    rw [← K.toCycles_i i j, Category.assoc, hu, K.toCycles_comp_homologyπ]
  let f : K ⟶ L :=
    { f := fun i => u i ≫ (e i).hom ≫ s i ≫ L.iCycles i
      comm' := by
        intro i j hij
        rw [← Category.assoc (K.d i j) (u j), hd]
        simp }
  have hf (i : ι) : homologyMap f i = (e i).hom := by
    apply (cancel_epi (K.homologyπ i)).mp
    rw [homologyπ_naturality]
    have hc : cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ s i := by
      apply (cancel_mono (L.iCycles i)).mp
      rw [cyclesMap_i]
      change K.iCycles i ≫ u i ≫ (e i).hom ≫ s i ≫ L.iCycles i = _
      simp [← Category.assoc, hu]
    rw [hc]
    simp [Category.assoc, hs]
  refine ⟨f, ?_, hf⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, hf]
  infer_instance
