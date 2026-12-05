import OMAStatements.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hUne e he
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U hU
  let 𝒱 : Y.OpenCover := Y.openCoverOfIsOpenCover V hV
  let g : ∀ i : Bool, 𝒱.X i ⟶ X := fun i => (e i).inv ≫ (U i).ι
  have hsurj : Function.Surjective f.base := by
    intro y
    obtain ⟨i, hy⟩ := hV.exists_mem y
    have hy' : ∃ z : (V i).toScheme, (V i).ι.base z = y := ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨z, hz⟩ := hy'
    refine ⟨(U i).ι.base ((e i).inv.base z), ?_⟩
    have hcomm := he i
    have heq1 : ((U i).ι ≫ f).base ((e i).inv.base z) = ((e i).hom ≫ (V i).ι).base ((e i).inv.base z) :=
      congrArg (fun φ : (U i).toScheme ⟶ Y => φ.base ((e i).inv.base z)) hcomm
    simpa [Scheme.Hom.comp_base, hz] using heq1
  have hf_dom : IsDominant f := ⟨hsurj.denseRange⟩
  have hg : ∀ i j : Bool, pullback.fst (𝒱.f i) (𝒱.f j) ≫ g i = pullback.snd (𝒱.f i) (𝒱.f j) ≫ g j := by
    intro i j
    change pullback.fst (V i).ι (V j).ι ≫ (e i).inv ≫ (U i).ι =
      pullback.snd (V i).ι (V j).ι ≫ (e j).inv ≫ (U j).ι
    let W := pullback (V i).ι (V j).ι
    have : IsReduced (V i).toScheme := isReduced_of_isOpenImmersion (V i).ι
    have : IsReduced W := isReduced_of_isOpenImmersion (pullback.fst (V i).ι (V j).ι)
    let p : W ⟶ Y := pullback.fst (V i).ι (V j).ι ≫ (V i).ι
    have : IsOpenImmersion p := inferInstance
    let W0 := (U i ⊓ U j).toScheme
    have hne : ((U i ⊓ U j : X.Opens) : Set X).Nonempty :=
      ((U j).isOpen.dense (hUne j)).inter_open_nonempty (U i : Set X) (U i).isOpen (hUne i)
    have hdense : Dense (Set.range (U i ⊓ U j).ι) := by
      rw [Scheme.Opens.range_ι]
      exact (U i ⊓ U j).isOpen.dense hne
    have : IsDominant (U i ⊓ U j).ι := ⟨hdense⟩
    have hleft : X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ (U i).ι = (U i ⊓ U j).ι :=
      X.homOfLE_ι _
    have hright : X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ (U j).ι = (U i ⊓ U j).ι :=
      X.homOfLE_ι _
    let ιW : W0 ⟶ W :=
      pullback.lift
        (X.homOfLE inf_le_left ≫ (e i).hom)
        (X.homOfLE inf_le_right ≫ (e j).hom)
        (by
          simp only [Category.assoc, ← he]
          rw [← Category.assoc, hleft, ← Category.assoc, hright])
    have hcomp : ιW ≫ p = (U i ⊓ U j).ι ≫ f := by
      simp only [p, ιW, ← Category.assoc, pullback.lift_fst]
      rw [Category.assoc, ← he, ← Category.assoc, hleft]
    have : IsDominant (ιW ≫ p) := by
      rw [hcomp]
      exact inferInstance
    have : IsDominant ιW := IsDominant.of_comp_of_isOpenImmersion ιW p
    refine ext_of_isDominant ιW ?_
    simp only [← Category.assoc, ιW, pullback.lift_fst, pullback.lift_snd]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hleft, hright]
  let g_inv : Y ⟶ X := 𝒱.glueMorphisms g hg
  have hg_spec : ∀ i : Bool, (V i).ι ≫ g_inv = (e i).inv ≫ (U i).ι :=
    fun i => 𝒱.ι_glueMorphisms g hg i
  have hfg : f ≫ g_inv = 𝟙 X := by
    refine 𝒰.hom_ext _ _ (fun i => ?_)
    change (U i).ι ≫ f ≫ g_inv = (U i).ι ≫ 𝟙 X
    rw [← Category.assoc, he i, Category.assoc, hg_spec i, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
  have hgf : g_inv ≫ f = 𝟙 Y := by
    refine 𝒱.hom_ext _ _ (fun i => ?_)
    change (V i).ι ≫ g_inv ≫ f = (V i).ι ≫ 𝟙 Y
    rw [← Category.assoc, hg_spec i, Category.assoc, he i, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp, Category.comp_id]
  exact ⟨⟨g_inv, hfg, hgf⟩⟩
