import OMAStatements.S_mo_466187

open OMA.S_mo_466187

namespace OMA.P_mo_466187

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

section

variable [boundedConstructible.IsTriangulated]

private lemma p_isLE_of_obj_isLE (p : TStructure ConstructibleDerived)
    (hp : IsPerverseStructure p) (X : ConstructibleDerived) (b : ℤ) (hb : X.obj.IsLE b) :
    p.IsLE X (b + 1) := by
  rw [← p.le_iff_isLE, hp]
  refine ⟨DerivedCategory.TStructure.t.isLE_of_le X.obj b (b + 1) (by lia), ?_⟩
  have hzero : IsZero (usualCohomology X.obj (b + 1)) :=
    DerivedCategory.isZero_of_isLE X.obj b (b + 1) (by lia)
  have hempty : {x : ℂ | ¬ IsZero (stalk (usualCohomology X.obj (b + 1)) x)} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact (TopCat.Presheaf.stalkFunctor Coefficients x).map_isZero
      ((TopCat.Sheaf.forget Coefficients (TopCat.of ℂ)).map_isZero hzero)
  rw [hempty]
  exact Set.finite_empty

private lemma p_isGE_of_obj_isGE (p : TStructure ConstructibleDerived)
    (hp : IsPerverseStructure p) (X : ConstructibleDerived) (a : ℤ) (ha : X.obj.IsGE a) :
    p.IsGE X a := by
  rw [p.isGE_iff_orthogonal (a - 1) a (by lia)]
  intro Z f hZ
  have hZ' : (boundedConstructible.ι.obj Z).IsLE (a - 1) :=
    ((hp Z (a - 1)).1 (p.le_of_isLE Z (a - 1))).1
  have hX' : (boundedConstructible.ι.obj X).IsGE a := ha
  have h0 : boundedConstructible.ι.map f = 0 :=
    DerivedCategory.TStructure.t.zero (boundedConstructible.ι.map f) (a - 1) a (by lia)
  exact boundedConstructible.ι.map_injective (by simpa using h0)

private lemma hasZeroGlobalCohomology_of_iso {A B : SheafComplex} (e : A ≅ B)
    (hB : HasZeroGlobalCohomology B) : HasZeroGlobalCohomology A := by
  intro n f
  have h0 : f ≫ (shiftFunctor SheafComplex n).map e.hom = 0 := hB n _
  rw [← cancel_mono ((shiftFunctor SheafComplex n).map e.hom), zero_comp]
  exact h0

private lemma truncGELEProjectorIso (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived)
    (hpex : ProjectorPerverseExact p projector) (k : ℤ) (C : ConstructibleDerived) :
    Nonempty (((p.truncGELE k k).obj (projector.obj C))⟦k⟧ ≅
      projector.obj (((p.truncGELE k k).obj C)⟦k⟧)) := by
  rcases hpex with ⟨hcomm, htri, hex⟩
  letI : projector.CommShift ℤ := hcomm
  have : projector.IsTriangulated := htri
  have truncIso : ∀ (m : ℤ) (X : ConstructibleDerived),
      Nonempty ((p.truncLT m).obj (projector.obj X) ≅ projector.obj ((p.truncLT m).obj X)) ∧
      Nonempty ((p.truncGE m).obj (projector.obj X) ≅ projector.obj ((p.truncGE m).obj X)) := by
    intro m X
    have h1 : p.IsLE (projector.obj ((p.truncLT m).obj X)) (m - 1) :=
      ⟨(hex _ (m - 1)).1 (p.le_of_isLE _ (m - 1))⟩
    have h3 : p.IsGE (projector.obj ((p.truncGE m).obj X)) m :=
      ⟨(hex _ m).2 (p.ge_of_isGE _ m)⟩
    have hdist : projector.mapTriangle.obj ((p.triangleLTGE m).obj X) ∈
        distTriang ConstructibleDerived :=
      projector.map_distinguished _ (p.triangleLTGE_distinguished m X)
    obtain ⟨e, _⟩ := p.triangle_iso_exists (p.triangleLTGE_distinguished m (projector.obj X)) hdist
      (Iso.refl (projector.obj X)) (m - 1) m
      inferInstance inferInstance h1 h3 (by lia)
    exact ⟨⟨Triangle.π₁.mapIso e⟩, ⟨Triangle.π₃.mapIso e⟩⟩
  obtain ⟨e1⟩ := (truncIso (k + 1) C).1
  obtain ⟨e2⟩ := (truncIso k ((p.truncLT (k + 1)).obj C)).2
  let e3 : (p.truncGELE k k).obj (projector.obj C) ≅
      projector.obj ((p.truncGELE k k).obj C) :=
    (p.truncGE k).mapIso e1 ≪≫ e2
  exact ⟨(shiftFunctor ConstructibleDerived k).mapIso e3 ≪≫
    (projector.commShiftIso k).symm.app ((p.truncGELE k k).obj C)⟩

private lemma truncGELE_bounds (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived)
    (hproj : IsProjector projector) (hpex : ProjectorPerverseExact p projector)
    (hperv : PervZeroCharacterization p) (C : ConstructibleDerived) (k : ℤ) :
    ∃ F : PlaneSheaf,
      Nonempty (((p.truncGELE k k).obj (projector.obj C)).obj⟦k⟧ ≅
        (inDegreeZero F)⟦(1 : ℤ)⟧) := by
  let Y := projector.obj C
  let Pk : ConstructibleDerived := ((p.truncGELE k k).obj Y)⟦k⟧
  have hle : p.le 0 Pk := (p.isLE_shift ((p.truncGELE k k).obj Y) k k 0 (by lia)).le
  have hge : p.ge 0 Pk := (p.isGE_shift ((p.truncGELE k k).obj Y) k k 0 (by lia)).ge
  obtain ⟨ePk⟩ := truncGELEProjectorIso p projector hpex k C
  have hzero : HasZeroGlobalCohomology Pk.obj :=
    hasZeroGlobalCohomology_of_iso (boundedConstructible.ι.mapIso ePk)
      (hproj.1 (((p.truncGELE k k).obj C)⟦k⟧))
  obtain ⟨F, _, _, ⟨eF⟩⟩ := (hperv Pk).1 ⟨hle, hge, hzero⟩
  exact ⟨F, ⟨(boundedConstructible.ι.commShiftIso k).symm.app ((p.truncGELE k k).obj Y) ≪≫ eF⟩⟩

private lemma truncGELE_obj_isLE_isGE (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived)
    (hproj : IsProjector projector) (hpex : ProjectorPerverseExact p projector)
    (hperv : PervZeroCharacterization p) (C : ConstructibleDerived) (k : ℤ) :
    ((p.truncGELE k k).obj (projector.obj C)).obj.IsLE (k - 1) ∧
    ((p.truncGELE k k).obj (projector.obj C)).obj.IsGE (k - 1) := by
  obtain ⟨F, ⟨e⟩⟩ := truncGELE_bounds p projector hproj hpex hperv C k
  let M := ((p.truncGELE k k).obj (projector.obj C)).obj
  have eM : M ≅ (inDegreeZero F)⟦1 - k⟧ :=
    (shiftEquiv SheafComplex k).unitIso.app M ≪≫
      (shiftFunctor SheafComplex (-k)).mapIso e ≪≫
      (shiftFunctorAdd' SheafComplex 1 (-k) (1 - k) (by lia)).symm.app (inDegreeZero F)
  have hle0 : (inDegreeZero F).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor PlaneSheaf 0).obj F).IsLE 0)
  have hge0 : (inDegreeZero F).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor PlaneSheaf 0).obj F).IsGE 0)
  have hle1 : ((inDegreeZero F)⟦1 - k⟧).IsLE (k - 1) :=
    DerivedCategory.TStructure.t.isLE_shift (inDegreeZero F) 0 (1 - k) (k - 1) (by lia)
  have hge1 : ((inDegreeZero F)⟦1 - k⟧).IsGE (k - 1) :=
    DerivedCategory.TStructure.t.isGE_shift (inDegreeZero F) 0 (1 - k) (k - 1) (by lia)
  exact ⟨DerivedCategory.TStructure.t.isLE_of_iso eM.symm (k - 1),
    DerivedCategory.TStructure.t.isGE_of_iso eM.symm (k - 1)⟩

private lemma truncLT_obj_isLE (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived)
    (hp : IsPerverseStructure p) (hproj : IsProjector projector)
    (hpex : ProjectorPerverseExact p projector) (hperv : PervZeroCharacterization p)
    (C : ConstructibleDerived) (n : ℤ) :
    ((p.truncLT n).obj (projector.obj C)).obj.IsLE (n - 2) := by
  let Y := projector.obj C
  obtain ⟨a, ha⟩ := Y.2.1.1
  have ha_p : p.IsGE Y a := p_isGE_of_obj_isGE p hp Y a ha
  have h_ind : ∀ (m : ℕ) (j : ℤ), j = a + m → ((p.truncLT j).obj Y).obj.IsLE (j - 2) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hja : j = a := by lia
      subst hja
      have hz : IsZero ((p.truncLT j).obj Y) := p.isZero_truncLT_obj_of_isGE j Y
      exact DerivedCategory.TStructure.t.isLE_of_isZero
        (boundedConstructible.ι.map_isZero hz) (j - 2)
    | succ m hm =>
      intro j hj
      have hm' := hm (j - 1) (by omega)
      have hk : ((p.truncGELE (j - 1) (j - 1)).obj Y).obj.IsLE (j - 1 - 1) :=
        (truncGELE_obj_isLE_isGE p projector hproj hpex hperv C (j - 1)).1
      have h1 : ((p.truncLT (j - 1)).obj Y).obj.IsLE (j - 2) :=
        ⟨DerivedCategory.TStructure.t.le_monotone (by omega : j - 1 - 2 ≤ j - 2) _ hm'.le⟩
      have h3 : ((p.truncGELT (j - 1) j).obj Y).obj.IsLE (j - 2) := by
        have hk_iso : (p.truncGELT (j - 1) j).obj Y ≅ (p.truncGELE (j - 1) (j - 1)).obj Y :=
          (p.truncGELEIsoTruncGELT (j - 1) (j - 1) j (by omega)).symm.app Y
        have hk' : (boundedConstructible.ι.obj ((p.truncGELE (j - 1) (j - 1)).obj Y)).IsLE (j - 2) :=
          ⟨DerivedCategory.TStructure.t.le_monotone (by omega : j - 1 - 1 ≤ j - 2) _ hk.le⟩
        exact ⟨(DerivedCategory.TStructure.t.le (j - 2)).prop_of_iso
          (boundedConstructible.ι.mapIso hk_iso).symm hk'.le⟩
      have hdist : boundedConstructible.ι.mapTriangle.obj
          ((p.triangleLTLTGELT (j - 1) j (by lia)).obj Y) ∈ distTriang SheafComplex :=
        boundedConstructible.ι.map_distinguished _
          (p.triangleLTLTGELT_distinguished (j - 1) j (by lia) Y)
      exact DerivedCategory.TStructure.t.isLE₂ _ hdist (j - 2) h1 h3
  by_cases hna : n ≤ a
  · have hgn : p.IsGE Y n := p.isGE_of_ge Y n a hna
    have hz : IsZero ((p.truncLT n).obj Y) := p.isZero_truncLT_obj_of_isGE n Y
    exact DerivedCategory.TStructure.t.isLE_of_isZero
      (boundedConstructible.ι.map_isZero hz) (n - 2)
  · exact h_ind (n - a).toNat n (by omega)

private lemma truncGE_obj_isGE (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived)
    (hp : IsPerverseStructure p) (hproj : IsProjector projector)
    (hpex : ProjectorPerverseExact p projector) (hperv : PervZeroCharacterization p)
    (C : ConstructibleDerived) (n : ℤ) :
    ((p.truncGE (n + 1)).obj (projector.obj C)).obj.IsGE n := by
  let Y := projector.obj C
  obtain ⟨b0, hb0⟩ := Y.2.1.2
  let b := b0 + 1
  have hb_p : p.IsLE Y b := p_isLE_of_obj_isLE p hp Y b0 hb0
  have h_ind : ∀ (m : ℕ) (j : ℤ), j = b + 1 - m → ((p.truncGE j).obj Y).obj.IsGE (j - 1) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hjb : j = b + 1 := by lia
      subst hjb
      have hz : IsZero ((p.truncGE (b + 1)).obj Y) :=
        p.isZero_truncGE_obj_of_isLE b (b + 1) rfl Y
      exact DerivedCategory.TStructure.t.isGE_of_isZero
        (boundedConstructible.ι.map_isZero hz) (b + 1 - 1)
    | succ m hm =>
      intro j hj
      have hm' := hm (j + 1) (by omega)
      have hcomm : (p.natTransTruncLTOfLE j (j + 1) (by omega)).app Y ≫ (p.truncLTι (j + 1)).app Y =
          (p.truncLTι j).app Y := by simp
      have H := someOctahedron hcomm
        (p.triangleLTLTGELT_distinguished j (j + 1) (by omega) Y)
        (p.triangleLTGE_distinguished (j + 1) Y)
        (p.triangleLTGE_distinguished j Y)
      have hdist : boundedConstructible.ι.mapTriangle.obj
          (Triangle.mk H.m₁ H.m₃ _) ∈ distTriang SheafComplex :=
        boundedConstructible.ι.map_distinguished _ H.mem
      have hk_iso : (p.truncGELT j (j + 1)).obj Y ≅ (p.truncGELE j j).obj Y :=
        (p.truncGELEIsoTruncGELT j j (j + 1) rfl).symm.app Y
      have hge_piece0 : ((p.truncGELE j j).obj Y).obj.IsGE (j - 1) :=
        (truncGELE_obj_isLE_isGE p projector hproj hpex hperv C j).2
      have hge_piece : DerivedCategory.TStructure.t.IsGE
          (boundedConstructible.ι.obj ((p.truncGELE j j).obj Y)) (j - 1) :=
        hge_piece0
      have h1 : (boundedConstructible.ι.obj ((p.truncGELT j (j + 1)).obj Y)).IsGE (j - 1) :=
        ⟨(DerivedCategory.TStructure.t.ge (j - 1)).prop_of_iso
          (boundedConstructible.ι.mapIso hk_iso).symm hge_piece.ge⟩
      have h3 : (boundedConstructible.ι.obj ((p.truncGE (j + 1)).obj Y)).IsGE (j - 1) :=
        ⟨DerivedCategory.TStructure.t.ge_antitone (by omega : j - 1 ≤ j + 1 - 1) _ hm'.ge⟩
      exact DerivedCategory.TStructure.t.isGE₂ _ hdist (j - 1) h1 h3
  by_cases hbn : b ≤ n
  · have hln : p.IsLE Y n := p.isLE_of_le Y b n hbn
    have hz : IsZero ((p.truncGE (n + 1)).obj Y) :=
      p.isZero_truncGE_obj_of_isLE n (n + 1) rfl Y
    exact DerivedCategory.TStructure.t.isGE_of_isZero
      (boundedConstructible.ι.map_isZero hz) n
  · have hspec := h_ind (b - n).toNat (n + 1) (by omega)
    exact ⟨DerivedCategory.TStructure.t.ge_antitone (by omega : n ≤ n + 1 - 1) _ hspec.ge⟩

end

end OMA.P_mo_466187

theorem OMA.solution : type_of% @OMA.S_mo_466187.main := by
  intro htri p projector hp hproj hpex hperv C n
  let Y := projector.obj C
  obtain ⟨F, ⟨eP⟩⟩ := OMA.P_mo_466187.truncGELE_bounds p projector hproj hpex hperv C n
  have hA : ((p.truncLT n).obj Y).obj.IsLE (n - 2) :=
    OMA.P_mo_466187.truncLT_obj_isLE p projector hp hproj hpex hperv C n
  have hB : ((p.truncGE (n + 1)).obj Y).obj.IsGE n :=
    OMA.P_mo_466187.truncGE_obj_isGE p projector hp hproj hpex hperv C n
  let T1 := OMA.S_mo_466187.boundedConstructible.ι.mapTriangle.obj
    ((p.triangleLTGE (n + 1)).obj Y)
  have hT1 : T1 ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    OMA.S_mo_466187.boundedConstructible.ι.map_distinguished _
      (p.triangleLTGE_distinguished (n + 1) Y)
  have hB_T1 : DerivedCategory.IsGE T1.obj₃ n := hB
  have hB_n1 : CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).obj T1.obj₃) :=
    (DerivedCategory.isGE_iff T1.obj₃ n).1 hB_T1 (n - 1) (by lia)
  have hB_n2 : CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 2)).obj T1.obj₃) :=
    (DerivedCategory.isGE_iff T1.obj₃ n).1 hB_T1 (n - 2) (by lia)
  have hepi1 : CategoryTheory.Epi
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T1.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T1 hT1 (n - 1)).2
      (hB_n1.eq_of_tgt _ _)
  have hmono1 : CategoryTheory.Mono
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T1.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T1 hT1 (n - 2) (n - 1) (by lia)).2
      (hB_n2.eq_of_src _ _)
  have hiso1 : CategoryTheory.IsIso
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T1.mor₁) :=
    @CategoryTheory.isIso_of_mono_of_epi _ _ _ _ _ _ hmono1 hepi1
  let iso1 : OMA.S_mo_466187.usualCohomology T1.obj₁ (n - 1) ≅
      OMA.S_mo_466187.usualCohomology T1.obj₂ (n - 1) :=
    @CategoryTheory.asIso _ _ _ _
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T1.mor₁) hiso1
  let T2 := OMA.S_mo_466187.boundedConstructible.ι.mapTriangle.obj
    ((p.triangleLTLTGELT n (n + 1) (by lia)).obj Y)
  have hT2 : T2 ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    OMA.S_mo_466187.boundedConstructible.ι.map_distinguished _
      (p.triangleLTLTGELT_distinguished n (n + 1) (by lia) Y)
  have hA_T2 : DerivedCategory.IsLE T2.obj₁ (n - 2) := hA
  have hA_n1 : CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).obj T2.obj₁) :=
    (DerivedCategory.isLE_iff T2.obj₁ (n - 2)).1 hA_T2 (n - 1) (by lia)
  have hA_n : CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf n).obj T2.obj₁) :=
    (DerivedCategory.isLE_iff T2.obj₁ (n - 2)).1 hA_T2 n (by lia)
  have hepi2 : CategoryTheory.Epi
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T2.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T2 hT2 (n - 1) n (by lia)).2
      (hA_n.eq_of_tgt _ _)
  have hmono2 : CategoryTheory.Mono
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T2.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T2 hT2 (n - 1)).2
      (hA_n1.eq_of_src _ _)
  have hiso2 : CategoryTheory.IsIso
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T2.mor₂) :=
    @CategoryTheory.isIso_of_mono_of_epi _ _ _ _ _ _ hmono2 hepi2
  let iso2 : OMA.S_mo_466187.usualCohomology T2.obj₂ (n - 1) ≅
      OMA.S_mo_466187.usualCohomology T2.obj₃ (n - 1) :=
    @CategoryTheory.asIso _ _ _ _
      ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (n - 1)).map T2.mor₂) hiso2
  let isoF0 : F ≅ OMA.S_mo_466187.usualCohomology (OMA.S_mo_466187.inDegreeZero F) 0 :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      OMA.S_mo_466187.PlaneSheaf 0).app F).symm
  let isoF1 : OMA.S_mo_466187.usualCohomology (OMA.S_mo_466187.inDegreeZero F) 0 ≅
      OMA.S_mo_466187.usualCohomology ((OMA.S_mo_466187.inDegreeZero F)⟦(1 : ℤ)⟧) (-1) := by
    dsimp only [OMA.S_mo_466187.usualCohomology, OMA.S_mo_466187.SheafComplex]
    exact (((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf 0).shiftIso
      1 (-1) 0 (by lia)).app (OMA.S_mo_466187.inDegreeZero F)).symm
  let isoF2 : OMA.S_mo_466187.usualCohomology ((OMA.S_mo_466187.inDegreeZero F)⟦(1 : ℤ)⟧) (-1) ≅
      OMA.S_mo_466187.usualCohomology (((p.truncGELE n n).obj Y).obj⟦n⟧) (-1) :=
    (DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf (-1)).mapIso eP.symm
  let isoF3 : OMA.S_mo_466187.usualCohomology (((p.truncGELE n n).obj Y).obj⟦n⟧) (-1) ≅
      OMA.S_mo_466187.usualCohomology ((p.truncGELE n n).obj Y).obj (n - 1) := by
    dsimp only [OMA.S_mo_466187.usualCohomology, OMA.S_mo_466187.SheafComplex]
    exact ((DerivedCategory.homologyFunctor OMA.S_mo_466187.PlaneSheaf 0).shiftIso
      n (-1) (n - 1) (by lia)).app ((p.truncGELE n n).obj Y).obj
  let isoF : F ≅ OMA.S_mo_466187.usualCohomology Y.obj (n - 1) :=
    isoF0 ≪≫ isoF1 ≪≫ isoF2 ≪≫ isoF3 ≪≫ iso2.symm ≪≫ iso1
  exact ⟨eP ≪≫ (CategoryTheory.shiftFunctor OMA.S_mo_466187.SheafComplex (1 : ℤ)).mapIso
    ((DerivedCategory.singleFunctor OMA.S_mo_466187.PlaneSheaf 0).mapIso isoF)⟩
