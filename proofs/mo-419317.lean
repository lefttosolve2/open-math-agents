import OMAStatements.S_mo_419317

namespace OMA.X_mo_419317

open CategoryTheory Category HomologicalComplex

theorem result : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  let a (i : ι) : K.X i ⟶ K.homology i :=
    Injective.factorThru (K.homologyπ i) (K.iCycles i)
  let b (i : ι) : L.homology i ⟶ L.cycles i :=
    Projective.factorThru (𝟙 _) (L.homologyπ i)
  have ha (i : ι) : K.iCycles i ≫ a i = K.homologyπ i := Injective.comp_factorThru _ _
  have hb (i : ι) : b i ≫ L.homologyπ i = 𝟙 _ := Projective.factorThru_comp _ _
  have had (i j : ι) : K.d i j ≫ a j = 0 := by
    rw [← K.toCycles_i i j, assoc, ha, K.toCycles_comp_homologyπ]
  let f : K ⟶ L :=
    { f := fun i => a i ≫ (e i).hom ≫ b i ≫ L.iCycles i
      comm' := by
        intro i j _
        simp only [assoc, iCycles_d, Limits.comp_zero]
        rw [← assoc (K.d i j), had, Limits.zero_comp] }
  have hCycles (i : ι) : cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ b i := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i]
    change K.iCycles i ≫ a i ≫ (e i).hom ≫ b i ≫ L.iCycles i =
      (K.homologyπ i ≫ (e i).hom ≫ b i) ≫ L.iCycles i
    rw [← assoc (K.iCycles i), ha]
    simp only [assoc]
  have hhom (i : ι) : homologyMap f i = (e i).hom := by
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hCycles]
    simp only [assoc, hb, comp_id]
  refine ⟨f, (quasiIso_iff f).2 fun i => ?_, hhom⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, hhom]
  infer_instance

end OMA.X_mo_419317

theorem OMA.solution : type_of% @OMA.S_mo_419317.main := OMA.X_mo_419317.result
