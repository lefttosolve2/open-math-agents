import OMAStatements.S_mo_231796

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Mo231796Proof

private lemma appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

private lemma cone_π_comp_hom {J : Type u} [Category.{u} J] {S : Scheme.{u}}
    {D : J ⥤ Over S} (c : Cone D) (i : J) :
    (c.π.app i).left ≫ (D.obj i).hom = c.pt.hom :=
  Over.w (c.π.app i)

private lemma isAffineOpen_toOpens {S : Scheme.{u}} (U : S.AffineZariskiSite) :
    IsAffineOpen U.toOpens :=
  U.2

private lemma ΓSpecIso_inv_comp_isoSpec_hom_appTop {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ hU.isoSpec.hom.appTop = U.topIso.inv := by
  have : IsAffine U.toScheme := hU
  change (Scheme.ΓSpecIso Γ(X, U)).inv ≫
    (U.toScheme.isoSpec.hom ≫ Spec.map U.topIso.inv).appTop = U.topIso.inv
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have htop : (Scheme.ΓSpecIso Γ(U.toScheme, ⊤)).inv ≫ U.toScheme.isoSpec.hom.appTop = 𝟙 _ := by
    simp [Scheme.isoSpec]
  rw [htop, Category.comp_id]

/-! ## Section 1: Existence of cofiltered limits of affine S-schemes -/

section HasLimitAffine

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]

private lemma const_comp_ι_eq {A : CommRingCat.{u}} (C : I ⥤ CommRingCat.{u})
    (gC : (Functor.const I).obj A ⟶ C) (i i₀ : I) :
    gC.app i ≫ colimit.ι C i = gC.app i₀ ≫ colimit.ι C i₀ := by
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  have step : ∀ {a b : I} (hab : a ≤ b),
      gC.app a ≫ colimit.ι C a = gC.app b ≫ colimit.ι C b := by
    intro a b hab
    rw [← colimit.w C (homOfLE hab), ← Category.assoc]
    have hnat := gC.naturality (homOfLE hab)
    dsimp at hnat
    rw [Category.id_comp] at hnat
    rw [← hnat]
  exact (step hik).trans (step hi₀k).symm

private noncomputable def colimitPushoutDesc {A B : CommRingCat.{u}} (f : A ⟶ B)
    (C D : I ⥤ CommRingCat.{u}) (m : C ⟶ D)
    (gC : (Functor.const I).obj A ⟶ C) (gD : (Functor.const I).obj B ⟶ D)
    (h : ∀ i : I, IsPushout f (gC.app i) (gD.app i) (m.app i))
    (s : PushoutCocone f (gC.app (Classical.arbitrary I) ≫
      colimit.ι C (Classical.arbitrary I))) :
    colimit D ⟶ s.pt :=
  colimit.desc D
    { pt := s.pt
      ι :=
      { app := fun i ↦
          (h i).desc s.inl (colimit.ι C i ≫ s.inr) (by
            rw [← Category.assoc, const_comp_ι_eq C gC i (Classical.arbitrary I), s.condition])
        naturality := fun {i j} u ↦ by
          dsimp
          rw [Category.comp_id]
          refine (h i).hom_ext ?_ ?_
          · rw [← Category.assoc]
            have hnat := gD.naturality u
            dsimp at hnat
            rw [Category.id_comp] at hnat
            rw [← hnat, (h j).inl_desc, (h i).inl_desc]
          · rw [← Category.assoc, ← m.naturality u, Category.assoc, (h j).inr_desc,
              ← Category.assoc, colimit.w, (h i).inr_desc] } }

private lemma isPushout_colimit {A B : CommRingCat.{u}} (f : A ⟶ B)
    (C D : I ⥤ CommRingCat.{u}) (m : C ⟶ D)
    (gC : (Functor.const I).obj A ⟶ C) (gD : (Functor.const I).obj B ⟶ D)
    (h : ∀ i : I, IsPushout f (gC.app i) (gD.app i) (m.app i)) :
    let i₀ : I := Classical.arbitrary I
    IsPushout f (gC.app i₀ ≫ colimit.ι C i₀) (gD.app i₀ ≫ colimit.ι D i₀) (colimMap m) := by
  intro i₀
  have hw : f ≫ (gD.app i₀ ≫ colimit.ι D i₀) =
      (gC.app i₀ ≫ colimit.ι C i₀) ≫ colimMap m := by
    rw [← Category.assoc, (h i₀).w, Category.assoc, Category.assoc, ι_colimMap]
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (colimitPushoutDesc f C D m gC gD h) ?_ ?_ ?_⟩⟩
  · intro s
    rw [Category.assoc, colimitPushoutDesc, colimit.ι_desc]
    exact (h i₀).inl_desc _ _ _
  · intro s
    refine colimit.hom_ext fun i ↦ ?_
    rw [← Category.assoc, ι_colimMap, Category.assoc, colimitPushoutDesc, colimit.ι_desc]
    exact (h i).inr_desc _ _ _
  · intro s k hk1 hk2
    refine colimit.hom_ext fun i ↦ ?_
    rw [colimitPushoutDesc, colimit.ι_desc]
    refine (h i).hom_ext ?_ ?_
    · rw [← Category.assoc, const_comp_ι_eq D gD i i₀, hk1, (h i).inl_desc]
    · calc m.app i ≫ colimit.ι D i ≫ k
          = (m.app i ≫ colimit.ι D i) ≫ k := (Category.assoc _ _ _).symm
        _ = (colimit.ι C i ≫ colimMap m) ≫ k := by rw [ι_colimMap]
        _ = colimit.ι C i ≫ (colimMap m ≫ k) := Category.assoc _ _ _
        _ = colimit.ι C i ≫ s.inr := by rw [hk2]
        _ = m.app i ≫ (h i).desc s.inl (colimit.ι C i ≫ s.inr) (by
            rw [← Category.assoc, const_comp_ι_eq C gC i i₀, s.condition]) :=
          ((h i).inr_desc _ _ _).symm

variable {S : Scheme.{u}} (D : Iᵒᵖ ⥤ Over S) [∀ i, IsAffineHom (D.obj i).hom]

private noncomputable abbrev ringDiag (U : S.AffineZariskiSite) : I ⥤ CommRingCat.{u} where
  obj i := Γ((D.obj (.op i)).left, (D.obj (.op i)).hom ⁻¹ᵁ U.toOpens)
  map {i j} u := (D.map u.op).left.appLE _ _ (by
    rw [← Scheme.Hom.comp_preimage, Over.w])
  map_id i := by
    have hmap : (D.map (𝟙 i).op).left = 𝟙 _ := by
      rw [op_id, D.map_id]; rfl
    rw [appLE_eq_of_eq hmap]
    change Scheme.Hom.appLE (𝟙 (D.obj (.op i)).left) ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens)
        ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens) le_rfl = 𝟙 _
    exact (Scheme.Hom.appLE_eq_app (𝟙 _)).trans (Scheme.Hom.id_app _)
  map_comp {i j k} u v := by
    have hmap : (D.map (u ≫ v).op).left = (D.map v.op).left ≫ (D.map u.op).left := by
      rw [op_comp, D.map_comp]; rfl
    rw [appLE_eq_of_eq hmap, Scheme.Hom.appLE_comp_appLE]

private noncomputable abbrev ringDiagMap {U V : S.AffineZariskiSite} (hUV : U ⟶ V) :
    ringDiag D V ⟶ ringDiag D U where
  app i := (D.obj (.op i)).left.presheaf.map
    (homOfLE ((D.obj (.op i)).hom.preimage_mono (Scheme.AffineZariskiSite.toOpens_mono hUV.le))).op
  naturality {i j} u := by
    dsimp [ringDiag]
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

omit [IsDirectedOrder I] [Nonempty I] [∀ i, IsAffineHom (D.obj i).hom] in
private lemma ringDiagMap_id (U : S.AffineZariskiSite) :
    ringDiagMap D (𝟙 U) = 𝟙 (ringDiag D U) := by
  refine NatTrans.ext (funext fun i ↦ ?_)
  dsimp [ringDiagMap]
  exact CategoryTheory.Functor.map_id _ _

omit [IsDirectedOrder I] [Nonempty I] [∀ i, IsAffineHom (D.obj i).hom] in
private lemma ringDiagMap_comp {U V W : S.AffineZariskiSite} (hUV : U ⟶ V) (hVW : V ⟶ W) :
    ringDiagMap D (hUV ≫ hVW) = ringDiagMap D hVW ≫ ringDiagMap D hUV := by
  refine NatTrans.ext (funext fun i ↦ ?_)
  dsimp [ringDiagMap]
  exact CategoryTheory.Functor.map_comp _ _ _

private noncomputable abbrev limitRingPresheaf : S.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := colimit (ringDiag D U.unop)
  map {V U} h := colimMap (ringDiagMap D h.unop)
  map_id U := by
    dsimp
    refine colimit.hom_ext fun i ↦ ?_
    rw [ι_colimMap, ringDiagMap_id]
    simp
  map_comp {W V U} h1 h2 := by
    dsimp
    refine colimit.hom_ext fun i ↦ ?_
    rw [ι_colimMap, ← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap, ← Category.assoc,
      ringDiagMap_comp]
    rfl

omit [IsDirectedOrder I] [Nonempty I] [∀ i, IsAffineHom (D.obj i).hom] in
private lemma hom_app_comp_ringDiag_map (U : S.AffineZariskiSite) {a b : I} (u : a ⟶ b) :
    (D.obj (.op a)).hom.app U.toOpens ≫ (ringDiag D U).map u =
      (D.obj (.op b)).hom.app U.toOpens := by
  dsimp [ringDiag]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hw : (D.map u.op).left ≫ (D.obj (.op a)).hom = (D.obj (.op b)).hom :=
    Over.w (D.map u.op)
  rw [appLE_eq_of_eq hw, ← Scheme.Hom.app_eq_appLE]

omit [∀ i, IsAffineHom (D.obj i).hom] in
private lemma struct_app_eq (U : S.AffineZariskiSite) (i j : I) :
    (D.obj (.op i)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) i =
    (D.obj (.op j)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) j := by
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  have step : ∀ {a b : I} (hab : a ≤ b),
      (D.obj (.op a)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) a =
      (D.obj (.op b)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) b := by
    intro a b hab
    calc (D.obj (.op a)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) a
        = (D.obj (.op a)).hom.app U.toOpens ≫
            ((ringDiag D U).map (homOfLE hab) ≫ colimit.ι (ringDiag D U) b) := by
          rw [colimit.w]
      _ = ((D.obj (.op a)).hom.app U.toOpens ≫ (ringDiag D U).map (homOfLE hab)) ≫
            colimit.ι (ringDiag D U) b := (Category.assoc _ _ _).symm
      _ = (D.obj (.op b)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) b := by
          rw [hom_app_comp_ringDiag_map]
  exact (step hik).trans (step hjk).symm

private noncomputable def limitRingStruct :
    (Scheme.AffineZariskiSite.toOpensFunctor S).op ⋙ S.presheaf ⟶ limitRingPresheaf D where
  app U := (D.obj (.op (Classical.arbitrary I))).hom.app U.unop.toOpens ≫
    colimit.ι (ringDiag D U.unop) (Classical.arbitrary I)
  naturality {V U} h := by
    dsimp [limitRingPresheaf, Scheme.AffineZariskiSite.toOpensFunctor]
    have hnat := (D.obj (.op (Classical.arbitrary I))).hom.naturality
      (homOfLE (Scheme.AffineZariskiSite.toOpens_mono h.unop.le)).op
    dsimp at hnat
    calc S.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono h.unop.le)).op ≫
            (D.obj (.op (Classical.arbitrary I))).hom.app U.unop.toOpens ≫
              colimit.ι (ringDiag D U.unop) (Classical.arbitrary I)
        = (S.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono h.unop.le)).op ≫
            (D.obj (.op (Classical.arbitrary I))).hom.app U.unop.toOpens) ≫
              colimit.ι (ringDiag D U.unop) (Classical.arbitrary I) :=
          (Category.assoc _ _ _).symm
      _ = ((D.obj (.op (Classical.arbitrary I))).hom.app V.unop.toOpens ≫
            (ringDiagMap D h.unop).app (Classical.arbitrary I)) ≫
              colimit.ι (ringDiag D U.unop) (Classical.arbitrary I) := by
          rw [hnat]
      _ = (D.obj (.op (Classical.arbitrary I))).hom.app V.unop.toOpens ≫
            ((ringDiagMap D h.unop).app (Classical.arbitrary I) ≫
              colimit.ι (ringDiag D U.unop) (Classical.arbitrary I)) :=
          Category.assoc _ _ _
      _ = (D.obj (.op (Classical.arbitrary I))).hom.app V.unop.toOpens ≫
            (colimit.ι (ringDiag D V.unop) (Classical.arbitrary I) ≫
              colimMap (ringDiagMap D h.unop)) := by
          rw [ι_colimMap]
      _ = ((D.obj (.op (Classical.arbitrary I))).hom.app V.unop.toOpens ≫
            colimit.ι (ringDiag D V.unop) (Classical.arbitrary I)) ≫
              colimMap (ringDiagMap D h.unop) :=
          (Category.assoc _ _ _).symm

omit [∀ i, IsAffineHom (D.obj i).hom] in
private lemma limitRingStruct_app (U : S.AffineZariskiSite) (i : I) :
    (limitRingStruct D).app (.op U) =
      (D.obj (.op i)).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) i :=
  struct_app_eq D U _ i

omit [IsDirectedOrder I] [Nonempty I] in
private lemma isPushout_basicOpen_obj (U : S.AffineZariskiSite) (r : Γ(S, U.toOpens)) (i : I) :
    IsPushout
      (S.presheaf.map (homOfLE (S.basicOpen_le r)).op)
      ((D.obj (.op i)).hom.app U.toOpens)
      ((D.obj (.op i)).hom.app (U.basicOpen r).toOpens)
      ((ringDiagMap D (homOfLE (U.basicOpen_le r))).app i) := by
  let X := (D.obj (.op i)).left
  let f := (D.obj (.op i)).hom
  have hXU : IsAffineOpen (f ⁻¹ᵁ U.toOpens) := (isAffineOpen_toOpens U).preimage f
  have hpre : f ⁻¹ᵁ (U.basicOpen r).toOpens = X.basicOpen (f.app U.toOpens r) :=
    Scheme.preimage_basicOpen f r
  let e : Γ(X, f ⁻¹ᵁ (U.basicOpen r).toOpens) ≅ Γ(X, X.basicOpen (f.app U.toOpens r)) :=
    X.presheaf.mapIso (eqToIso hpre.symm).op
  let resS : Γ(S, U.toOpens) ⟶ Γ(S, S.basicOpen r) :=
    S.presheaf.map (homOfLE (S.basicOpen_le r)).op
  let αU : Γ(S, U.toOpens) ⟶ Γ(X, f ⁻¹ᵁ U.toOpens) := f.app U.toOpens
  let αUf : Γ(S, S.basicOpen r) ⟶ Γ(X, X.basicOpen (f.app U.toOpens r)) :=
    f.app (U.basicOpen r).toOpens ≫ e.hom
  let resX : Γ(X, f ⁻¹ᵁ U.toOpens) ⟶ Γ(X, X.basicOpen (f.app U.toOpens r)) :=
    X.presheaf.map (homOfLE (X.basicOpen_le (f.app U.toOpens r))).op
  have hloc : IsPushout resS αU αUf resX := by
    have hcomm : resS ≫ αUf = αU ≫ resX := by
      have hnat := f.naturality (homOfLE (S.basicOpen_le r)).op
      dsimp at hnat
      calc resS ≫ αUf
          = (S.presheaf.map (homOfLE (S.basicOpen_le r)).op ≫
              f.app (S.basicOpen r)) ≫ e.hom :=
            (Category.assoc _ _ _).symm
        _ = (f.app U.toOpens ≫
              X.presheaf.map (homOfLE (f.preimage_mono (S.basicOpen_le r))).op) ≫ e.hom := by
            rw [hnat]
        _ = αU ≫ (X.presheaf.map (homOfLE (f.preimage_mono (S.basicOpen_le r))).op ≫ e.hom) :=
            Category.assoc _ _ _
        _ = αU ≫ resX := by
            congr 1
            dsimp [e, resX]
            exact (CategoryTheory.Functor.map_comp X.presheaf _ _).symm
    algebraize [resS.hom, αU.hom, αUf.hom, resX.hom, resX.hom.comp αU.hom]
    have : IsScalarTower Γ(S, U.toOpens) Γ(S, S.basicOpen r)
        Γ(X, X.basicOpen (f.app U.toOpens r)) :=
      .of_algebraMap_eq' congr($(hcomm).hom).symm
    have : IsLocalization.Away r Γ(S, S.basicOpen r) :=
      (isAffineOpen_toOpens U).isLocalization_basicOpen r
    have : IsLocalization.Away (f.app U.toOpens r) Γ(X, X.basicOpen (f.app U.toOpens r)) :=
      hXU.isLocalization_basicOpen (f.app U.toOpens r)
    have hpush : Algebra.IsPushout Γ(S, U.toOpens) Γ(X, f ⁻¹ᵁ U.toOpens)
        Γ(S, S.basicOpen r) Γ(X, X.basicOpen (f.app U.toOpens r)) := by
      refine (Algebra.isLocalization_iff_isPushout
        (R := Γ(S, U.toOpens)) (T := Γ(X, f ⁻¹ᵁ U.toOpens))
        (B := Γ(X, X.basicOpen (f.app U.toOpens r)))
        (.powers r) Γ(S, S.basicOpen r)).mp ?_
      simpa [RingHom.algebraMap_toAlgebra, Algebra.algebraMapSubmonoid, Submonoid.map_powers] using
        (inferInstance : IsLocalization.Away (f.app U.toOpens r)
          Γ(X, X.basicOpen (f.app U.toOpens r)))
    have hpush' : Algebra.IsPushout Γ(S, U.toOpens) Γ(S, S.basicOpen r)
        Γ(X, f ⁻¹ᵁ U.toOpens) Γ(X, X.basicOpen (f.app U.toOpens r)) := by
      rw [Algebra.IsPushout.comm]
      exact hpush
    exact (CommRingCat.isPushout_iff_isPushout ..).mpr hpush'
  refine hloc.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_ ?_
  · simp [resS]
  · simp [αU, f]
  · have he : (f.app (U.basicOpen r).toOpens ≫ e.hom) ≫ e.inv = f.app (U.basicOpen r).toOpens := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change (f.app (U.basicOpen r).toOpens ≫ e.hom) ≫ e.inv =
      𝟙 Γ(S, (U.basicOpen r).toOpens) ≫ f.app (U.basicOpen r).toOpens
    rw [he, Category.id_comp]
  · dsimp [ringDiagMap, resX, X, f, e]
    rw [Category.id_comp]
    exact (CategoryTheory.Functor.map_comp (D.obj (.op i)).left.presheaf _ _).symm

private lemma limitRingStruct_coequifibered : (limitRingStruct D).Coequifibered := by
  rintro ⟨V⟩ ⟨U⟩ h
  obtain ⟨r, hr⟩ := h.unop.le
  obtain rfl : V.basicOpen r = U := Subtype.ext hr
  have hhom : h = (homOfLE (V.basicOpen_le r)).op := Subsingleton.elim _ _
  rw [hhom]
  let gC : (Functor.const I).obj Γ(S, V.toOpens) ⟶ ringDiag D V :=
    { app := fun i ↦ (D.obj (.op i)).hom.app V.toOpens
      naturality := fun {i j} u ↦ by
        change 𝟙 Γ(S, V.toOpens) ≫ (D.obj (.op j)).hom.app V.toOpens =
          (D.obj (.op i)).hom.app V.toOpens ≫ (ringDiag D V).map u
        rw [Category.id_comp]
        exact (hom_app_comp_ringDiag_map D V u).symm }
  let gD : (Functor.const I).obj Γ(S, (V.basicOpen r).toOpens) ⟶ ringDiag D (V.basicOpen r) :=
    { app := fun i ↦ (D.obj (.op i)).hom.app (V.basicOpen r).toOpens
      naturality := fun {i j} u ↦ by
        change 𝟙 Γ(S, (V.basicOpen r).toOpens) ≫ (D.obj (.op j)).hom.app (V.basicOpen r).toOpens =
          (D.obj (.op i)).hom.app (V.basicOpen r).toOpens ≫ (ringDiag D (V.basicOpen r)).map u
        rw [Category.id_comp]
        exact (hom_app_comp_ringDiag_map D (V.basicOpen r) u).symm }
  exact isPushout_colimit (S.presheaf.map (homOfLE (S.basicOpen_le r)).op)
    (ringDiag D V) (ringDiag D (V.basicOpen r))
    (ringDiagMap D (homOfLE (V.basicOpen_le r))) gC gD
    (fun i ↦ isPushout_basicOpen_obj D V r i)

private noncomputable abbrev limitGluingData :
    (Scheme.AffineZariskiSite.directedCover S).RelativeGluingData :=
  Scheme.AffineZariskiSite.relativeGluingData (limitRingStruct_coequifibered D)

private lemma isLocallyDirected_limitGluingData :
    ((limitGluingData D).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

private noncomputable def limitProj (i : Iᵒᵖ) :
    (limitGluingData D).glued ⟶ (D.obj i).left := by
  have := isLocallyDirected_limitGluingData D
  exact colimit.desc (limitGluingData D).functor
    { pt := (D.obj i).left
      ι :=
      { app := fun U ↦
          Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
            ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec
        naturality := fun {U V} hUV ↦ by
          dsimp [limitGluingData, Scheme.AffineZariskiSite.relativeGluingData,
            limitRingPresheaf]
          rw [Category.comp_id]
          calc Spec.map (colimMap (ringDiagMap D hUV)) ≫
                  Spec.map (colimit.ι (ringDiag D V) i.unop) ≫
                    ((isAffineOpen_toOpens V).preimage (D.obj i).hom).fromSpec
              = (Spec.map (colimMap (ringDiagMap D hUV)) ≫
                  Spec.map (colimit.ι (ringDiag D V) i.unop)) ≫
                    ((isAffineOpen_toOpens V).preimage (D.obj i).hom).fromSpec :=
                (Category.assoc _ _ _).symm
            _ = Spec.map (colimit.ι (ringDiag D V) i.unop ≫
                  colimMap (ringDiagMap D hUV)) ≫
                    ((isAffineOpen_toOpens V).preimage (D.obj i).hom).fromSpec := by
                rw [Spec.map_comp]
            _ = Spec.map ((ringDiagMap D hUV).app i.unop ≫
                  colimit.ι (ringDiag D U) i.unop) ≫
                    ((isAffineOpen_toOpens V).preimage (D.obj i).hom).fromSpec := by
                rw [ι_colimMap]
            _ = Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
                  Spec.map ((ringDiagMap D hUV).app i.unop) ≫
                    ((isAffineOpen_toOpens V).preimage (D.obj i).hom).fromSpec := by
                rw [Spec.map_comp, Category.assoc]
            _ = Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
                  ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec := by
                congr 1
                dsimp [ringDiagMap]
                have hle : (D.obj i).hom ⁻¹ᵁ U.toOpens ≤ (D.obj i).hom ⁻¹ᵁ V.toOpens :=
                  (D.obj i).hom.preimage_mono (Scheme.AffineZariskiSite.toOpens_mono hUV.le)
                exact ((isAffineOpen_toOpens V).preimage (D.obj i).hom).map_fromSpec
                  ((isAffineOpen_toOpens U).preimage (D.obj i).hom) (homOfLE hle).op } }

private lemma limitProj_comp_hom (i : Iᵒᵖ) :
    limitProj D i ≫ (D.obj i).hom = (limitGluingData D).toBase := by
  have := isLocallyDirected_limitGluingData D
  refine colimit.hom_ext fun U ↦ ?_
  rw [← Category.assoc, limitProj, colimit.ι_desc, (limitGluingData D).ι_toBase]
  dsimp [limitGluingData, Scheme.AffineZariskiSite.relativeGluingData,
    Scheme.AffineZariskiSite.restrictIsoSpec]
  have h1 : ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec ≫ (D.obj i).hom =
      Spec.map ((D.obj i).hom.app U.toOpens) ≫ (isAffineOpen_toOpens U).fromSpec := by
    rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, Category.assoc, ← morphismRestrict_ι,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso _).inv ≫
        (((D.obj i).hom ∣_ U.toOpens) ≫ (isAffineOpen_toOpens U).isoSpec.hom).appTop =
      (Scheme.ΓSpecIso _).inv ≫
        (((isAffineOpen_toOpens U).preimage (D.obj i).hom).isoSpec.hom ≫
          Spec.map ((D.obj i).hom.app U.toOpens)).appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ΓSpecIso_inv_comp_isoSpec_hom_appTop,
      Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, ΓSpecIso_inv_comp_isoSpec_hom_appTop]
    rw [Scheme.Hom.appTop, ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_app_top,
      Iso.inv_hom_id_assoc, Scheme.Hom.appLE_eq_app]
  have hcalc : (Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
      ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec) ≫ (D.obj i).hom =
      Spec.map ((limitRingStruct D).app (.op U)) ≫ (isAffineOpen_toOpens U).fromSpec := by
    calc (Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
            ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec) ≫ (D.obj i).hom
        = Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
            (((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec ≫ (D.obj i).hom) :=
          Category.assoc _ _ _
      _ = Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
            Spec.map ((D.obj i).hom.app U.toOpens) ≫ (isAffineOpen_toOpens U).fromSpec := by
          rw [h1]
      _ = Spec.map ((D.obj i).hom.app U.toOpens ≫ colimit.ι (ringDiag D U) i.unop) ≫
            (isAffineOpen_toOpens U).fromSpec := by
          rw [← Category.assoc, ← Spec.map_comp]
      _ = Spec.map ((limitRingStruct D).app (.op U)) ≫ (isAffineOpen_toOpens U).fromSpec :=
          congrArg (Spec.map · ≫ (isAffineOpen_toOpens U).fromSpec)
            (limitRingStruct_app D U i.unop).symm
  refine hcalc.trans ?_
  dsimp only [IsAffineOpen.fromSpec]
  exact (Category.assoc _ _ _).symm

private lemma limitProj_w {j i : Iᵒᵖ} (u : j ⟶ i) :
    limitProj D j ≫ (D.map u).left = limitProj D i := by
  have := isLocallyDirected_limitGluingData D
  refine colimit.hom_ext fun U ↦ ?_
  dsimp [limitProj]
  rw [← Category.assoc, colimit.ι_desc, colimit.ι_desc]
  change (Spec.map (colimit.ι (ringDiag D U) j.unop) ≫
      ((isAffineOpen_toOpens U).preimage (D.obj j).hom).fromSpec) ≫ (D.map u).left =
    Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
      ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec
  rw [← colimit.w (ringDiag D U) u.unop, Spec.map_comp, Category.assoc, Category.assoc]
  congr 1
  let g := (D.map u).left.resLE ((D.obj i).hom ⁻¹ᵁ U.toOpens) ((D.obj j).hom ⁻¹ᵁ U.toOpens)
    (by rw [← Scheme.Hom.comp_preimage, Over.w])
  have hg : ((D.obj j).hom ⁻¹ᵁ U.toOpens).ι ≫ (D.map u).left =
      g ≫ ((D.obj i).hom ⁻¹ᵁ U.toOpens).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
  rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, Category.assoc, hg, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫
      (g ≫ ((isAffineOpen_toOpens U).preimage (D.obj i).hom).isoSpec.hom).appTop =
    (Scheme.ΓSpecIso _).inv ≫
      (((isAffineOpen_toOpens U).preimage (D.obj j).hom).isoSpec.hom ≫
        Spec.map ((ringDiag D U).map u.unop)).appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ΓSpecIso_inv_comp_isoSpec_hom_appTop,
    Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, ΓSpecIso_inv_comp_isoSpec_hom_appTop]
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]
  rfl

private noncomputable def limitCone : Cone D where
  pt := Over.mk (limitGluingData D).toBase
  π :=
  { app := fun i ↦ Over.homMk (limitProj D i) (limitProj_comp_hom D i)
    naturality := fun {j i} u ↦ by
      ext
      dsimp
      rw [Category.id_comp]
      exact (limitProj_w D u).symm }

private noncomputable def localRingMapOfCone (s : Cone D) (U : S.AffineZariskiSite) :
    (limitRingPresheaf D).obj (.op U) ⟶ Γ((s.pt.hom ⁻¹ᵁ U.toOpens).toScheme, ⊤) :=
  colimit.desc (ringDiag D U)
    { pt := Γ((s.pt.hom ⁻¹ᵁ U.toOpens).toScheme, ⊤)
      ι :=
      { app := fun i ↦
          (s.π.app (.op i)).left.appLE ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens) (s.pt.hom ⁻¹ᵁ U.toOpens)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫
            (s.pt.hom ⁻¹ᵁ U.toOpens).topIso.inv
        naturality := fun {i j} u ↦ by
          dsimp [ringDiag]
          rw [Category.comp_id, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
          congr 1
          have hw : (s.π.app (.op j)).left ≫ (D.map u.op).left = (s.π.app (.op i)).left :=
            congr($(s.w u.op).left)
          exact appLE_eq_of_eq hw _ _ _ } }

private noncomputable def localLiftOfCone (s : Cone D) (U : S.AffineZariskiSite) :
    (s.pt.hom ⁻¹ᵁ U.toOpens).toScheme ⟶ Spec (colimit (ringDiag D U)) :=
  (ΓSpec.adjunction.homEquiv (s.pt.hom ⁻¹ᵁ U.toOpens).toScheme (.op _))
    (localRingMapOfCone D s U).op

omit [∀ i, IsAffineHom (D.obj i).hom] in
private lemma localLiftOfCone_appTop (s : Cone D) (U : S.AffineZariskiSite) :
    (Scheme.ΓSpecIso _).inv ≫ (localLiftOfCone D s U).appTop =
      localRingMapOfCone D s U :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (localRingMapOfCone D s U)

private lemma localLiftOfCone_comp_proj (s : Cone D) (U : S.AffineZariskiSite) (i : I) :
    localLiftOfCone D s U ≫ Spec.map (colimit.ι (ringDiag D U) i) ≫
      ((isAffineOpen_toOpens U).preimage (D.obj (.op i)).hom).fromSpec =
    (s.pt.hom ⁻¹ᵁ U.toOpens).ι ≫ (s.π.app (.op i)).left := by
  have : IsAffine ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens).toScheme :=
    (isAffineOpen_toOpens U).preimage (D.obj (.op i)).hom
  let g := (s.π.app (.op i)).left.resLE ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens)
    (s.pt.hom ⁻¹ᵁ U.toOpens) (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom])
  have hg : (s.pt.hom ⁻¹ᵁ U.toOpens).ι ≫ (s.π.app (.op i)).left =
      g ≫ ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
  rw [hg, IsAffineOpen.fromSpec, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫
      (localLiftOfCone D s U ≫ Spec.map (colimit.ι (ringDiag D U) i)).appTop =
    (Scheme.ΓSpecIso _).inv ≫
      (g ≫ ((isAffineOpen_toOpens U).preimage (D.obj (.op i)).hom).isoSpec.hom).appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, localLiftOfCone_appTop, localRingMapOfCone, colimit.ι_desc,
    Scheme.Hom.comp_appTop, ← Category.assoc, ΓSpecIso_inv_comp_isoSpec_hom_appTop]
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

omit [∀ i, IsAffineHom (D.obj i).hom] in
private lemma localLiftOfCone_natural (s : Cone D) {U V : S.AffineZariskiSite} (hUV : U ⟶ V) :
    s.pt.left.homOfLE (s.pt.hom.preimage_mono (Scheme.AffineZariskiSite.toOpens_mono hUV.le)) ≫
      localLiftOfCone D s V =
    localLiftOfCone D s U ≫ Spec.map (colimMap (ringDiagMap D hUV)) := by
  let hle := s.pt.hom.preimage_mono (Scheme.AffineZariskiSite.toOpens_mono hUV.le)
  apply AlgebraicGeometry.ext_to_Spec
  refine colimit.hom_ext fun i ↦ ?_
  change colimit.ι (ringDiag D V) i ≫ ((Scheme.ΓSpecIso _).inv ≫
      (s.pt.left.homOfLE hle ≫ localLiftOfCone D s V).appTop) =
    colimit.ι (ringDiag D V) i ≫ ((Scheme.ΓSpecIso _).inv ≫
      (localLiftOfCone D s U ≫ Spec.map (colimMap (ringDiagMap D hUV))).appTop)
  have hL : (Scheme.ΓSpecIso _).inv ≫ (s.pt.left.homOfLE hle ≫ localLiftOfCone D s V).appTop =
      localRingMapOfCone D s V ≫ (s.pt.left.homOfLE hle).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, localLiftOfCone_appTop]
  have hR : (Scheme.ΓSpecIso _).inv ≫
      (localLiftOfCone D s U ≫ Spec.map (colimMap (ringDiagMap D hUV))).appTop =
      colimMap (ringDiagMap D hUV) ≫ localRingMapOfCone D s U := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, localLiftOfCone_appTop]
  have hιV : colimit.ι (ringDiag D V) i ≫ localRingMapOfCone D s V =
      (s.π.app (.op i)).left.appLE ((D.obj (.op i)).hom ⁻¹ᵁ V.toOpens) (s.pt.hom ⁻¹ᵁ V.toOpens)
        (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫
        (s.pt.hom ⁻¹ᵁ V.toOpens).topIso.inv := colimit.ι_desc _ i
  have hιU : colimit.ι (ringDiag D U) i ≫ localRingMapOfCone D s U =
      (s.π.app (.op i)).left.appLE ((D.obj (.op i)).hom ⁻¹ᵁ U.toOpens) (s.pt.hom ⁻¹ᵁ U.toOpens)
        (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫
        (s.pt.hom ⁻¹ᵁ U.toOpens).topIso.inv := colimit.ι_desc _ i
  rw [hL, hR, ← Category.assoc, hιV, ← Category.assoc, ι_colimMap,
    Category.assoc ((ringDiagMap D hUV).app i), hιU]
  dsimp [ringDiagMap]
  rw [Category.assoc, Scheme.Hom.map_appLE_assoc]
  have hle' : s.pt.hom ⁻¹ᵁ U.toOpens ≤ 𝟙 s.pt.left ⁻¹ᵁ (s.pt.hom ⁻¹ᵁ V.toOpens) := hle
  have hid : Scheme.Hom.appLE (𝟙 s.pt.left) (s.pt.hom ⁻¹ᵁ V.toOpens) (s.pt.hom ⁻¹ᵁ U.toOpens) hle' =
      s.pt.left.presheaf.map (homOfLE hle).op := by
    have h1 := Scheme.Hom.appLE_map (𝟙 s.pt.left) (U := s.pt.hom ⁻¹ᵁ V.toOpens)
      (V := s.pt.hom ⁻¹ᵁ V.toOpens) le_rfl (homOfLE hle).op
    have h2 : Scheme.Hom.appLE (𝟙 s.pt.left) (s.pt.hom ⁻¹ᵁ V.toOpens)
        (s.pt.hom ⁻¹ᵁ V.toOpens) le_rfl = 𝟙 _ :=
      (Scheme.Hom.appLE_eq_app (𝟙 _)).trans (Scheme.Hom.id_app _)
    rw [h2, Category.id_comp] at h1
    exact h1.symm
  have hhom : s.pt.left.homOfLE hle =
      Scheme.Hom.resLE (𝟙 s.pt.left) (s.pt.hom ⁻¹ᵁ V.toOpens) (s.pt.hom ⁻¹ᵁ U.toOpens) hle' := by
    rw [← cancel_mono (s.pt.hom ⁻¹ᵁ V.toOpens).ι, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι, Category.comp_id]
  have htop : (s.pt.hom ⁻¹ᵁ V.toOpens).topIso.inv ≫ (s.pt.left.homOfLE hle).appTop =
      s.pt.left.presheaf.map (homOfLE hle).op ≫ (s.pt.hom ⁻¹ᵁ U.toOpens).topIso.inv := by
    rw [hhom, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc, hid]
  rw [htop, ← Category.assoc, Scheme.Hom.appLE_map]

private lemma iSup_affineZariskiSite_eq_top (X : Scheme.{u}) :
    (⨆ U : X.AffineZariskiSite, U.toOpens) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := iSup_affineOpens_eq_top X
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by rw [h]; trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U.1, U.2⟩, hU⟩

private noncomputable def limitGluingι (U : S.AffineZariskiSite) :
    Spec (colimit (ringDiag D U)) ⟶ (limitGluingData D).glued :=
  (limitGluingData D).cover.f U

private lemma isOpenImmersion_limitGluingι (U : S.AffineZariskiSite) :
    IsOpenImmersion (limitGluingι D U) :=
  (limitGluingData D).cover.map_prop U

private lemma preimage_toBase_eq_range_limitGluingι (U : S.AffineZariskiSite) :
    (limitGluingData D).toBase.base ⁻¹' (U.toOpens : Set S) =
      Set.range (limitGluingι D U).base := by
  have h := (limitGluingData D).preimage_toBase_eq_range_ι U
  rw [Scheme.AffineZariskiSite.directedCover_f, Scheme.Opens.range_ι] at h
  exact h

private lemma limitGluingι_comp_limitProj (U : S.AffineZariskiSite) (i : Iᵒᵖ) :
    limitGluingι D U ≫ limitProj D i =
      Spec.map (colimit.ι (ringDiag D U) i.unop) ≫
        ((isAffineOpen_toOpens U).preimage (D.obj i).hom).fromSpec := by
  have := isLocallyDirected_limitGluingData D
  exact colimit.ι_desc _ U

private lemma map_comp_limitGluingι {U V : S.AffineZariskiSite} (hUV : U ⟶ V) :
    Spec.map (colimMap (ringDiagMap D hUV)) ≫ limitGluingι D V = limitGluingι D U := by
  have := isLocallyDirected_limitGluingData D
  exact colimit.w (limitGluingData D).functor hUV

private noncomputable abbrev coneOpenCover (s : Cone D) : s.pt.left.OpenCover :=
  s.pt.left.openCoverOfIsOpenCover
    (fun U : S.AffineZariskiSite ↦ s.pt.hom ⁻¹ᵁ U.toOpens)
    (.mk (by
      rw [← Scheme.Hom.preimage_iSup, iSup_affineZariskiSite_eq_top S]
      simp))

private noncomputable def coneLocalMap (s : Cone D) (U : (coneOpenCover D s).I₀) :
    (coneOpenCover D s).X U ⟶ (limitGluingData D).glued :=
  let U' : S.AffineZariskiSite := U
  localLiftOfCone D s U' ≫ limitGluingι D U'

private lemma limitLiftGlueCompat (s : Cone D) (U V : (coneOpenCover D s).I₀) :
    pullback.fst ((coneOpenCover D s).f U) ((coneOpenCover D s).f V) ≫ coneLocalMap D s U =
      pullback.snd ((coneOpenCover D s).f U) ((coneOpenCover D s).f V) ≫ coneLocalMap D s V := by
  let U' : S.AffineZariskiSite := U
  let V' : S.AffineZariskiSite := V
  let P := pullback (s.pt.hom ⁻¹ᵁ U'.toOpens).ι (s.pt.hom ⁻¹ᵁ V'.toOpens).ι
  let pU : P ⟶ (s.pt.hom ⁻¹ᵁ U'.toOpens).toScheme :=
    pullback.fst (s.pt.hom ⁻¹ᵁ U'.toOpens).ι (s.pt.hom ⁻¹ᵁ V'.toOpens).ι
  let pV : P ⟶ (s.pt.hom ⁻¹ᵁ V'.toOpens).toScheme :=
    pullback.snd (s.pt.hom ⁻¹ᵁ U'.toOpens).ι (s.pt.hom ⁻¹ᵁ V'.toOpens).ι
  let pS : P ⟶ s.pt.left := pU ≫ (s.pt.hom ⁻¹ᵁ U'.toOpens).ι
  change pU ≫ (localLiftOfCone D s U' ≫ limitGluingι D U') =
    pV ≫ (localLiftOfCone D s V' ≫ limitGluingι D V')
  have hcov_exists : ∀ x : P, ∃ W : {W : S.AffineZariskiSite // W ≤ U' ∧ W ≤ V'},
      (pS ≫ s.pt.hom).base x ∈ W.1.toOpens := fun x ↦ by
    have hxU : (pS ≫ s.pt.hom).base x ∈ U'.toOpens := (pU.base x).2
    have hxV : (pS ≫ s.pt.hom).base x ∈ V'.toOpens := by
      have hcond : pU ≫ (s.pt.hom ⁻¹ᵁ U'.toOpens).ι = pV ≫ (s.pt.hom ⁻¹ᵁ V'.toOpens).ι :=
        pullback.condition
      change s.pt.hom.base ((pU ≫ (s.pt.hom ⁻¹ᵁ U'.toOpens).ι).base x) ∈ V'.toOpens
      rw [hcond]
      exact (pV.base x).2
    obtain ⟨r, r', heq, hxr⟩ := exists_basicOpen_le_affine_inter U'.2 V'.2 _ ⟨hxU, hxV⟩
    refine ⟨⟨U'.basicOpen r, U'.basicOpen_le r, ?_⟩, hxr⟩
    exact ⟨r', heq.symm⟩
  classical
  choose Wx hWx using hcov_exists
  let 𝒲 : P.OpenCover := P.openCoverOfIsOpenCover
    (fun x : P ↦ (pS ≫ s.pt.hom) ⁻¹ᵁ (Wx x).1.toOpens)
    (.mk (by
      rw [eq_top_iff]
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hWx x⟩))
  refine 𝒲.hom_ext _ _ fun (x : P) ↦ ?_
  let W := Wx x
  let hWU : W.1 ⟶ U' := homOfLE W.2.1
  let hWV : W.1 ⟶ V' := homOfLE W.2.2
  let ιW : (s.pt.hom ⁻¹ᵁ W.1.toOpens).toScheme ⟶ P :=
    pullback.lift
      (s.pt.left.homOfLE (s.pt.hom.preimage_mono
        (Scheme.AffineZariskiSite.toOpens_mono hWU.le)))
      (s.pt.left.homOfLE (s.pt.hom.preimage_mono
        (Scheme.AffineZariskiSite.toOpens_mono hWV.le)))
      (by simp)
  let m : ((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens).toScheme ⟶ (s.pt.hom ⁻¹ᵁ W.1.toOpens).toScheme :=
    pS.resLE (s.pt.hom ⁻¹ᵁ W.1.toOpens) ((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens)
      (by rw [Scheme.Hom.comp_preimage])
  have hm : m ≫ ιW = ((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens).ι := by
    refine pullback.hom_ext ?_ ?_
    · refine (cancel_mono (s.pt.hom ⁻¹ᵁ U'.toOpens).ι).mp ?_
      have h1 : (m ≫ ιW) ≫ pU = m ≫ s.pt.left.homOfLE (s.pt.hom.preimage_mono
          (Scheme.AffineZariskiSite.toOpens_mono hWU.le)) :=
        (Category.assoc m ιW pU).trans (congrArg (m ≫ ·) (pullback.lift_fst _ _ _))
      rw [h1, Category.assoc m, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
      exact (Category.assoc _ _ _).symm
    · refine (cancel_mono (s.pt.hom ⁻¹ᵁ V'.toOpens).ι).mp ?_
      have h1 : (m ≫ ιW) ≫ pV = m ≫ s.pt.left.homOfLE (s.pt.hom.preimage_mono
          (Scheme.AffineZariskiSite.toOpens_mono hWV.le)) :=
        (Category.assoc m ιW pV).trans (congrArg (m ≫ ·) (pullback.lift_snd _ _ _))
      have hcond : pU ≫ (s.pt.hom ⁻¹ᵁ U'.toOpens).ι = pV ≫ (s.pt.hom ⁻¹ᵁ V'.toOpens).ι :=
        pullback.condition
      rw [h1, Category.assoc m, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
      exact (congrArg (((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens).ι ≫ ·) hcond).trans
        (Category.assoc _ _ _).symm
  change ((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens).ι ≫ pU ≫ localLiftOfCone D s U' ≫ limitGluingι D U' =
    ((pS ≫ s.pt.hom) ⁻¹ᵁ W.1.toOpens).ι ≫ pV ≫ localLiftOfCone D s V' ≫ limitGluingι D V'
  have hιWU : ιW ≫ pU = s.pt.left.homOfLE (s.pt.hom.preimage_mono
      (Scheme.AffineZariskiSite.toOpens_mono hWU.le)) := pullback.lift_fst _ _ _
  have hιWV : ιW ≫ pV = s.pt.left.homOfLE (s.pt.hom.preimage_mono
      (Scheme.AffineZariskiSite.toOpens_mono hWV.le)) := pullback.lift_snd _ _ _
  have hstep : ιW ≫ pU ≫ localLiftOfCone D s U' ≫ limitGluingι D U' =
      ιW ≫ pV ≫ localLiftOfCone D s V' ≫ limitGluingι D V' := by
    rw [← Category.assoc ιW pU, hιWU, ← Category.assoc ιW pV, hιWV,
      ← Category.assoc _ (localLiftOfCone D s U'),
      ← Category.assoc _ (localLiftOfCone D s V'),
      localLiftOfCone_natural D s hWU, localLiftOfCone_natural D s hWV,
      Category.assoc, Category.assoc,
      map_comp_limitGluingι, map_comp_limitGluingι]
  rw [← hm, Category.assoc m, Category.assoc m, hstep]

private noncomputable def limitLiftOfConeLeft (s : Cone D) :
    s.pt.left ⟶ (limitGluingData D).glued :=
  (coneOpenCover D s).glueMorphisms (coneLocalMap D s) (limitLiftGlueCompat D s)

private noncomputable def limitLiftOfCone (s : Cone D) : s.pt ⟶ (limitCone D).pt :=
  Over.homMk (limitLiftOfConeLeft D s) (by
    refine (coneOpenCover D s).hom_ext _ _ fun U ↦ ?_
    dsimp only [limitCone, limitLiftOfConeLeft]
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    let U' : S.AffineZariskiSite := U
    change (localLiftOfCone D s U' ≫ limitGluingι D U') ≫ (limitGluingData D).toBase =
      (s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ s.pt.hom
    have hi := limitProj_comp_hom D (.op (Classical.arbitrary I))
    rw [← hi, Category.assoc, ← Category.assoc (limitGluingι D U'),
      limitGluingι_comp_limitProj, ← Category.assoc, localLiftOfCone_comp_proj,
      Category.assoc, cone_π_comp_hom])

private lemma limitLiftOfCone_fac (s : Cone D) (i : Iᵒᵖ) :
    limitLiftOfCone D s ≫ (limitCone D).π.app i = s.π.app i := by
  ext
  change limitLiftOfConeLeft D s ≫ limitProj D i = (s.π.app i).left
  refine (coneOpenCover D s).hom_ext _ _ fun U ↦ ?_
  dsimp only [limitLiftOfConeLeft]
  rw [Scheme.Cover.ι_glueMorphisms_assoc]
  let U' : S.AffineZariskiSite := U
  change (localLiftOfCone D s U' ≫ limitGluingι D U') ≫ limitProj D i =
    (s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ (s.π.app i).left
  rw [Category.assoc, limitGluingι_comp_limitProj]
  exact localLiftOfCone_comp_proj D s U' i.unop

private lemma limitLiftOfCone_uniq (s : Cone D) (m : s.pt ⟶ (limitCone D).pt)
    (hm : ∀ i, m ≫ (limitCone D).π.app i = s.π.app i) :
    m = limitLiftOfCone D s := by
  ext
  let mL : s.pt.left ⟶ (limitGluingData D).glued := m.left
  change mL = limitLiftOfConeLeft D s
  refine (coneOpenCover D s).hom_ext _ _ fun U ↦ ?_
  dsimp only [limitLiftOfConeLeft]
  rw [Scheme.Cover.ι_glueMorphisms]
  let U' : S.AffineZariskiSite := U
  have := isOpenImmersion_limitGluingι D U'
  have hrange : Set.range (((s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ mL).base) ⊆
      Set.range ((limitGluingι D U').base) := by
    rw [← preimage_toBase_eq_range_limitGluingι D U']
    rintro _ ⟨x, rfl⟩
    change (limitGluingData D).toBase.base (mL.base ((s.pt.hom ⁻¹ᵁ U'.toOpens).ι.base x)) ∈
      U'.toOpens
    have hw : mL ≫ (limitGluingData D).toBase = s.pt.hom := Over.w m
    rw [← Scheme.Hom.comp_apply, hw]
    exact x.2
  let liftM : (s.pt.hom ⁻¹ᵁ U'.toOpens).toScheme ⟶ Spec (colimit (ringDiag D U')) :=
    IsOpenImmersion.lift (limitGluingι D U') ((s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ mL) hrange
  have hliftM : liftM ≫ limitGluingι D U' = (s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ mL :=
    IsOpenImmersion.lift_fac _ _ _
  change (s.pt.hom ⁻¹ᵁ U'.toOpens).ι ≫ mL = localLiftOfCone D s U' ≫ limitGluingι D U'
  rw [← hliftM]
  congr 1
  apply AlgebraicGeometry.ext_to_Spec
  refine colimit.hom_ext fun i ↦ ?_
  have hproj : liftM ≫ Spec.map (colimit.ι (ringDiag D U') i) ≫
      ((isAffineOpen_toOpens U').preimage (D.obj (.op i)).hom).fromSpec =
      localLiftOfCone D s U' ≫ Spec.map (colimit.ι (ringDiag D U') i) ≫
      ((isAffineOpen_toOpens U').preimage (D.obj (.op i)).hom).fromSpec := by
    rw [localLiftOfCone_comp_proj, ← limitGluingι_comp_limitProj D U' (.op i),
      ← Category.assoc, hliftM, Category.assoc]
    have hmi : mL ≫ limitProj D (.op i) = (s.π.app (.op i)).left :=
      congr($(hm (.op i)).left)
    rw [hmi]
  have hproj' : liftM ≫ Spec.map (colimit.ι (ringDiag D U') i) =
      localLiftOfCone D s U' ≫ Spec.map (colimit.ι (ringDiag D U') i) := by
    rw [IsAffineOpen.fromSpec] at hproj
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc] at hproj
    have hcancel := (cancel_mono ((D.obj (.op i)).hom ⁻¹ᵁ U'.toOpens).ι).mp hproj
    exact (cancel_mono ((isAffineOpen_toOpens U').preimage (D.obj (.op i)).hom).isoSpec.inv).mp
      hcancel
  change colimit.ι (ringDiag D U') i ≫ ((Scheme.ΓSpecIso _).inv ≫ liftM.appTop) =
    colimit.ι (ringDiag D U') i ≫ ((Scheme.ΓSpecIso _).inv ≫ (localLiftOfCone D s U').appTop)
  have hL : colimit.ι (ringDiag D U') i ≫ ((Scheme.ΓSpecIso _).inv ≫ liftM.appTop) =
      (Scheme.ΓSpecIso _).inv ≫ (liftM ≫ Spec.map (colimit.ι (ringDiag D U') i)).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc (Scheme.ΓSpecIso _).inv,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hR : colimit.ι (ringDiag D U') i ≫
      ((Scheme.ΓSpecIso _).inv ≫ (localLiftOfCone D s U').appTop) =
      (Scheme.ΓSpecIso _).inv ≫
        (localLiftOfCone D s U' ≫ Spec.map (colimit.ι (ringDiag D U') i)).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc (Scheme.ΓSpecIso _).inv,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rw [hL, hR, hproj']

private noncomputable def isLimitLimitCone : IsLimit (limitCone D) :=
  IsLimit.mk (limitLiftOfCone D) (limitLiftOfCone_fac D) (limitLiftOfCone_uniq D)

private lemma hasLimit_of_isAffineHom : HasLimit D :=
  ⟨⟨limitCone D, isLimitLimitCone D⟩⟩

end HasLimitAffine

/-! ## Section 2: Clopen equalizer locus for finite etale morphisms -/

section ClopenEqualizer

private lemma exists_clopen_eq_locus {Z U S X : Scheme.{u}}
    (fZ : Z ⟶ U) (u : U ⟶ S) (fX : X ⟶ S)
    [IsFinite fZ] [Etale fZ] [IsFinite fX] [Etale fX]
    (a b : Z ⟶ X) (ha : a ≫ fX = fZ ≫ u) (hb : b ≫ fX = fZ ≫ u) :
    ∃ K : Set U, IsClopen K ∧
      (∀ {T : Scheme.{u}} (m : T ⟶ Z),
        Disjoint (Set.range (m ≫ fZ).base) K → m ≫ a = m ≫ b) ∧
      (∀ (W : U.Opens), (fZ ⁻¹ᵁ W).ι ≫ a = (fZ ⁻¹ᵁ W).ι ≫ b → Disjoint (W : Set U) K) := by
  have : IsSeparated fX := @IsSeparated.of_isAffineHom _ _ fX inferInstance
  have : IsOpenImmersion (pullback.diagonal fX) :=
    FormallyUnramified.isOpenImmersion_diagonal fX
  have : IsClosedImmersion (pullback.diagonal fX) := inferInstance
  let p : Z ⟶ pullback fX fX := pullback.lift a b (ha.trans hb.symm)
  let e : pullback p (pullback.diagonal fX) ⟶ Z := pullback.fst p (pullback.diagonal fX)
  have : IsOpenImmersion e := inferInstance
  have : IsClosedImmersion e := inferInstance
  have heq : e ≫ a = e ≫ b := by
    have h1 : e ≫ p = pullback.snd p (pullback.diagonal fX) ≫ pullback.diagonal fX :=
      pullback.condition
    have hfst : e ≫ p ≫ pullback.fst fX fX =
        pullback.snd p (pullback.diagonal fX) ≫ pullback.diagonal fX ≫ pullback.fst fX fX := by
      rw [← Category.assoc, h1, Category.assoc]
    have hsnd : e ≫ p ≫ pullback.snd fX fX =
        pullback.snd p (pullback.diagonal fX) ≫ pullback.diagonal fX ≫ pullback.snd fX fX := by
      rw [← Category.assoc, h1, Category.assoc]
    simp only [p, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id] at hfst hsnd
    exact hfst.trans hsnd.symm
  let K : Set U := fZ.base '' (Set.range e.base)ᶜ
  have hKclopen : IsClopen K := by
    have hopenC : IsOpen (Set.range e.base)ᶜ := e.isClosedEmbedding.isClosed_range.isOpen_compl
    have hclosedC : IsClosed (Set.range e.base)ᶜ := e.isOpenEmbedding.isOpen_range.isClosed_compl
    exact ⟨fZ.isClosedMap _ hclosedC, fZ.isOpenMap _ hopenC⟩
  refine ⟨K, hKclopen, ?_, ?_⟩
  · intro T m hdisj
    have hsub : Set.range m.base ⊆ Set.range e.base := by
      rintro z ⟨t, rfl⟩
      by_contra hnot
      have hmem : fZ.base (m.base t) ∈ K := ⟨m.base t, hnot, rfl⟩
      have hmem2 : fZ.base (m.base t) ∈ Set.range (m ≫ fZ).base := ⟨t, rfl⟩
      exact Set.disjoint_left.mp hdisj hmem2 hmem
    let m' : T ⟶ pullback p (pullback.diagonal fX) := IsOpenImmersion.lift e m hsub
    have hm' : m' ≫ e = m := IsOpenImmersion.lift_fac e m hsub
    rw [← hm', Category.assoc, heq, ← Category.assoc]
  · intro W hW
    rw [Set.disjoint_left]
    rintro y hyW ⟨z, hznot, rfl⟩
    have hfact : (fZ ⁻¹ᵁ W).ι ≫ p = ((fZ ⁻¹ᵁ W).ι ≫ a) ≫ pullback.diagonal fX := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, hW]
    let l : (fZ ⁻¹ᵁ W).toScheme ⟶ pullback p (pullback.diagonal fX) :=
      pullback.lift (fZ ⁻¹ᵁ W).ι ((fZ ⁻¹ᵁ W).ι ≫ a) hfact
    have hl : l ≫ e = (fZ ⁻¹ᵁ W).ι := pullback.lift_fst _ _ _
    have hzmem : z ∈ Set.range e.base := by
      refine ⟨l.base ⟨z, hyW⟩, ?_⟩
      change (l ≫ e).base ⟨z, hyW⟩ = z
      rw [hl]
      rfl
    exact hznot hzmem

end ClopenEqualizer

/-! ## Section 3: Basic helpers for affine opens and finite etale maps -/

private lemma exists_affineOpen_mem {S : Scheme.{u}} (s : S) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U := by
  have h := iSup_affineOpens_eq_top S
  have hmem : s ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by rw [h]; trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  exact ⟨U.1, U.2, hU⟩

private lemma exists_affineOpen_mem_le {S : Scheme.{u}} (O : S.Opens) {s : S} (hs : s ∈ O) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ U ≤ O := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, hUO⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hs O.isOpen
  exact ⟨U, hU, hsU, hUO⟩

private lemma isFinite_map_left {J : Type u} [Category.{u} J] {S : Scheme.{u}}
    (D : J ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] {j i : J} (u : j ⟶ i) :
    IsFinite (D.map u).left := by
  have : IsSeparated (D.obj i).hom := @IsSeparated.of_isAffineHom _ _ (D.obj i).hom inferInstance
  have : IsFinite ((D.map u).left ≫ (D.obj i).hom) := by
    rw [Over.w]; infer_instance
  exact IsFinite.of_comp (D.map u).left (D.obj i).hom

private lemma etale_map_left {J : Type u} [Category.{u} J] {S : Scheme.{u}}
    (D : J ⥤ Over S) [∀ i, Etale (D.obj i).hom] {j i : J} (u : j ⟶ i) :
    Etale (D.map u).left := by
  have : Etale ((D.map u).left ≫ (D.obj i).hom) := by
    rw [Over.w]; infer_instance
  exact Etale.of_comp (f := (D.map u).left) (D.obj i).hom

private lemma isAffineHom_map_left {J : Type u} [Category.{u} J] {S : Scheme.{u}}
    (D : J ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] {j i : J} (u : j ⟶ i) :
    IsAffineHom (D.map u).left := by
  have := isFinite_map_left D u
  infer_instance

private lemma effectiveEpi_resLE_of_surj_fin_etale {Y₁ Y₂ S : Scheme.{u}}
    (q : Y₁ ⟶ Y₂) (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) (hq : q ≫ f₂ = f₁)
    [IsFinite q] [Etale q] [Surjective q] (V : S.Opens) :
    EffectiveEpi (q.resLE (f₂ ⁻¹ᵁ V) (f₁ ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq])) := by
  have heq : q ⁻¹ᵁ (f₂ ⁻¹ᵁ V) = f₁ ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hq]
  have hiso : (q.resLE (f₂ ⁻¹ᵁ V) (f₁ ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq])) =
      (Y₁.isoOfEq heq).inv ≫ (q ∣_ (f₂ ⁻¹ᵁ V)) := by
    rw [← cancel_mono (f₂ ⁻¹ᵁ V).ι]
    simp [Scheme.isoOfEq_inv_ι_assoc]
  have hpb : IsPullback (q ∣_ (f₂ ⁻¹ᵁ V)) (q ⁻¹ᵁ (f₂ ⁻¹ᵁ V)).ι (f₂ ⁻¹ᵁ V).ι q :=
    isPullback_morphismRestrict q (f₂ ⁻¹ᵁ V)
  have : Surjective (q ∣_ (f₂ ⁻¹ᵁ V)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : Flat (q ∣_ (f₂ ⁻¹ᵁ V)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : QuasiCompact (q ∣_ (f₂ ⁻¹ᵁ V)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : Surjective ((Y₁.isoOfEq heq).inv ≫ (q ∣_ (f₂ ⁻¹ᵁ V))) := inferInstance
  have : Flat ((Y₁.isoOfEq heq).inv ≫ (q ∣_ (f₂ ⁻¹ᵁ V))) := inferInstance
  have : QuasiCompact ((Y₁.isoOfEq heq).inv ≫ (q ∣_ (f₂ ⁻¹ᵁ V))) := inferInstance
  rw [hiso]
  infer_instance

/-! ## Section 4: Local comparison over affine opens and global injectivity -/

section FiniteEtaleCofiltered

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {S : Scheme.{u}}

private lemma exists_hom_comp_eq_comp_over_affine_aux
    (D' : Iᵒᵖ ⥤ Scheme.{u}) (fD : ∀ j : Iᵒᵖ, D'.obj j ⟶ S)
    (hfD : ∀ {j₁ j₂ : Iᵒᵖ} (u : j₁ ⟶ j₂), D'.map u ≫ fD j₂ = fD j₁)
    (hfD_aff : ∀ j, IsAffineHom (fD j))
    (X : Scheme.{u}) (fX : X ⟶ S) [LocallyOfFiniteType fX]
    (c' : Cone D') (hc' : IsLimit c') (fC : c'.pt ⟶ S)
    (hπD : ∀ j : Iᵒᵖ, c'.π.app j ≫ fD j = fC)
    {U : S.Opens} (hU : IsAffineOpen U)
    {i : Iᵒᵖ} (a b : (fD i ⁻¹ᵁ U).toScheme ⟶ X)
    (ha : a ≫ fX = (fD i ⁻¹ᵁ U).ι ≫ fD i)
    (hb : b ≫ fX = (fD i ⁻¹ᵁ U).ι ≫ fD i)
    (hab : (c'.π.app i).resLE (fD i ⁻¹ᵁ U) (fC ⁻¹ᵁ U)
      (by rw [← Scheme.Hom.comp_preimage, hπD]) ≫ a =
      (c'.π.app i).resLE (fD i ⁻¹ᵁ U) (fC ⁻¹ᵁ U)
      (by rw [← Scheme.Hom.comp_preimage, hπD]) ≫ b) :
    ∃ (k : Iᵒᵖ) (u : k ⟶ i),
      (D'.map u).resLE (fD i ⁻¹ᵁ U) (fD k ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, hfD]) ≫ a =
      (D'.map u).resLE (fD i ⁻¹ᵁ U) (fD k ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, hfD]) ≫ b := by
  let Ui : (D'.obj i).Opens := fD i ⁻¹ᵁ U
  let OD := opensDiagram D' i Ui
  let OC := opensCone D' c' i Ui
  have hOC : IsLimit OC := isLimitOpensCone D' c' hc' i Ui
  have : ∀ j : Over i, IsAffine (OD.obj j) := fun j ↦ by
    change IsAffineOpen (D'.map j.hom ⁻¹ᵁ (fD i ⁻¹ᵁ U))
    rw [← Scheme.Hom.comp_preimage, hfD]
    have := hfD_aff j.left
    exact hU.preimage (fD j.left)
  have : ∀ j : Over i, CompactSpace (OD.obj j) := fun j ↦ inferInstance
  have : ∀ j : Over i, QuasiSeparatedSpace (OD.obj j) := fun j ↦ inferInstance
  let t : OD ⟶ (Functor.const (Over i)).obj S :=
    { app := fun j ↦ (D'.map j.hom ⁻¹ᵁ Ui).ι ≫ fD j.left
      naturality := fun {j₁ j₂} f ↦ by
        change (D'.map f.left).resLE (D'.map j₂.hom ⁻¹ᵁ Ui) (D'.map j₁.hom ⁻¹ᵁ Ui)
            (by rw [← Scheme.Hom.comp_preimage (D'.map f.left), ← D'.map_comp, Over.w f]) ≫
            ((D'.map j₂.hom ⁻¹ᵁ Ui).ι ≫ fD j₂.left) =
          ((D'.map j₁.hom ⁻¹ᵁ Ui).ι ≫ fD j₁.left) ≫ 𝟙 S
        rw [Scheme.Hom.resLE_comp_ι_assoc, hfD, Category.comp_id] }
  let i₀ : Over i := Over.mk (𝟙 i)
  have heq_i₀ : (D'.map i₀.hom ⁻¹ᵁ Ui) = Ui := by
    have hmap : D'.map i₀.hom = 𝟙 (D'.obj i) := D'.map_id i
    rw [hmap]; rfl
  let e_i₀ : OD.obj i₀ ≅ Ui.toScheme := (D'.obj i).isoOfEq heq_i₀
  have heq_pt : (c'.π.app i ⁻¹ᵁ Ui) = (fC ⁻¹ᵁ U) := by
    change c'.π.app i ⁻¹ᵁ (fD i ⁻¹ᵁ U) = fC ⁻¹ᵁ U
    rw [← Scheme.Hom.comp_preimage, hπD]
  let e_pt : OC.pt ≅ (fC ⁻¹ᵁ U).toScheme := c'.pt.isoOfEq heq_pt
  have hπ_i₀ : OC.π.app i₀ ≫ e_i₀.hom =
      e_pt.hom ≫ (c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
        (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD]) := by
    refine (cancel_mono Ui.ι).mp ?_
    change ((c'.π.app i₀.left).resLE (D'.map i₀.hom ⁻¹ᵁ Ui) (c'.π.app i ⁻¹ᵁ Ui)
        (by rw [← Scheme.Hom.comp_preimage (c'.π.app i₀.left), c'.w]) ≫
        ((D'.obj i).isoOfEq heq_i₀).hom) ≫ Ui.ι =
      ((c'.pt.isoOfEq heq_pt).hom ≫ (c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
        (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD])) ≫ Ui.ι
    rw [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.isoOfEq_hom_ι_assoc]
    rfl
  have hab' : OC.π.app i₀ ≫ (e_i₀.hom ≫ a) = OC.π.app i₀ ≫ (e_i₀.hom ≫ b) := by
    calc OC.π.app i₀ ≫ (e_i₀.hom ≫ a)
        = (OC.π.app i₀ ≫ e_i₀.hom) ≫ a := (Category.assoc _ _ _).symm
      _ = (e_pt.hom ≫ (c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
            (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD])) ≫ a := by rw [hπ_i₀]
      _ = e_pt.hom ≫ ((c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
            (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD]) ≫ a) :=
          Category.assoc _ _ _
      _ = e_pt.hom ≫ ((c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
            (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD]) ≫ b) :=
          congrArg (e_pt.hom ≫ ·) hab
      _ = (e_pt.hom ≫ (c'.π.app i).resLE Ui (fC ⁻¹ᵁ U)
            (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hπD])) ≫ b :=
          (Category.assoc _ _ _).symm
      _ = (OC.π.app i₀ ≫ e_i₀.hom) ≫ b := by rw [← hπ_i₀]
      _ = OC.π.app i₀ ≫ (e_i₀.hom ≫ b) := Category.assoc _ _ _
  have ha' : t.app i₀ = (e_i₀.hom ≫ a) ≫ fX := by
    rw [Category.assoc, ha]
    exact (Scheme.isoOfEq_hom_ι_assoc (D'.obj i) heq_i₀ (fD i)).symm
  have hb' : t.app i₀ = (e_i₀.hom ≫ b) ≫ fX := by
    rw [Category.assoc, hb]
    exact (Scheme.isoOfEq_hom_ι_assoc (D'.obj i) heq_i₀ (fD i)).symm
  obtain ⟨k, u, hu⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    OD t fX OC hOC (e_i₀.hom ≫ a) (e_i₀.hom ≫ b) ha' hb' hab'
  have hu_hom : D'.map u.left ≫ fD i = fD k.left := hfD u.left
  refine ⟨k.left, u.left, ?_⟩
  have heq_k : (fD k.left ⁻¹ᵁ U) = (D'.map k.hom ⁻¹ᵁ Ui) := by
    change fD k.left ⁻¹ᵁ U = D'.map k.hom ⁻¹ᵁ (fD i ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, hfD]
  let e_k : (fD k.left ⁻¹ᵁ U).toScheme ≅ OD.obj k := (D'.obj k.left).isoOfEq heq_k
  have hmap_k : e_k.hom ≫ OD.map u ≫ e_i₀.hom =
      (D'.map u.left).resLE Ui (fD k.left ⁻¹ᵁ U)
        (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hu_hom]) := by
    refine (cancel_mono Ui.ι).mp ?_
    change (((D'.obj k.left).isoOfEq heq_k).hom ≫
        (D'.map u.left).resLE (D'.map i₀.hom ⁻¹ᵁ Ui) (D'.map k.hom ⁻¹ᵁ Ui)
          (by rw [← Scheme.Hom.comp_preimage (D'.map u.left), ← D'.map_comp, Over.w u]) ≫
        ((D'.obj i).isoOfEq heq_i₀).hom) ≫ Ui.ι =
      ((D'.map u.left).resLE Ui (fD k.left ⁻¹ᵁ U)
        (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hu_hom])) ≫ Ui.ι
    rw [Category.assoc, Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.resLE_comp_ι,
      Scheme.isoOfEq_hom_ι_assoc, Scheme.Hom.resLE_comp_ι]
  calc (D'.map u.left).resLE Ui (fD k.left ⁻¹ᵁ U)
          (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hu_hom]) ≫ a
      = (e_k.hom ≫ OD.map u ≫ e_i₀.hom) ≫ a := by rw [hmap_k]
    _ = e_k.hom ≫ OD.map u ≫ (e_i₀.hom ≫ a) := by
        rw [Category.assoc, Category.assoc]
    _ = e_k.hom ≫ OD.map u ≫ (e_i₀.hom ≫ b) := by rw [hu]
    _ = (e_k.hom ≫ OD.map u ≫ e_i₀.hom) ≫ b := by
        rw [← Category.assoc (OD.map u) e_i₀.hom b, ← Category.assoc e_k.hom]
    _ = (D'.map u.left).resLE Ui (fD k.left ⁻¹ᵁ U)
          (by dsimp only [Ui]; rw [← Scheme.Hom.comp_preimage, hu_hom]) ≫ b := by rw [hmap_k]

private lemma exists_π_app_comp_eq_over_affine_aux
    (D' : Iᵒᵖ ⥤ Scheme.{u}) (fD : ∀ j : Iᵒᵖ, D'.obj j ⟶ S)
    (hfD : ∀ {j₁ j₂ : Iᵒᵖ} (u : j₁ ⟶ j₂), D'.map u ≫ fD j₂ = fD j₁)
    (hfD_aff : ∀ j, IsAffineHom (fD j))
    (X : Scheme.{u}) (fX : X ⟶ S) [LocallyOfFinitePresentation fX]
    (c' : Cone D') (hc' : IsLimit c') (fC : c'.pt ⟶ S)
    (hπD : ∀ j : Iᵒᵖ, c'.π.app j ≫ fD j = fC)
    {U : S.Opens} (hU : IsAffineOpen U) (i₀ : Iᵒᵖ)
    (h : c'.pt ⟶ X) (hh : h ≫ fX = fC) :
    ∃ (j : Iᵒᵖ) (_ : j ⟶ i₀) (g : (fD j ⁻¹ᵁ U).toScheme ⟶ X),
      (c'.π.app j).resLE (fD j ⁻¹ᵁ U) (fC ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, hπD]) ≫ g =
        (fC ⁻¹ᵁ U).ι ≫ h ∧
      g ≫ fX = (fD j ⁻¹ᵁ U).ι ≫ fD j := by
  let Ui : (D'.obj i₀).Opens := fD i₀ ⁻¹ᵁ U
  let OD := opensDiagram D' i₀ Ui
  let OC := opensCone D' c' i₀ Ui
  have hOC : IsLimit OC := isLimitOpensCone D' c' hc' i₀ Ui
  have : ∀ j : Over i₀, IsAffine (OD.obj j) := fun j ↦ by
    change IsAffineOpen (D'.map j.hom ⁻¹ᵁ (fD i₀ ⁻¹ᵁ U))
    rw [← Scheme.Hom.comp_preimage, hfD]
    have := hfD_aff j.left
    exact hU.preimage (fD j.left)
  have : ∀ j : Over i₀, CompactSpace (OD.obj j) := fun j ↦ inferInstance
  have : ∀ j : Over i₀, QuasiSeparatedSpace (OD.obj j) := fun j ↦ inferInstance
  let t : OD ⟶ (Functor.const (Over i₀)).obj S :=
    { app := fun j ↦ (D'.map j.hom ⁻¹ᵁ Ui).ι ≫ fD j.left
      naturality := fun {j₁ j₂} f ↦ by
        change (D'.map f.left).resLE (D'.map j₂.hom ⁻¹ᵁ Ui) (D'.map j₁.hom ⁻¹ᵁ Ui)
            (by rw [← Scheme.Hom.comp_preimage (D'.map f.left), ← D'.map_comp, Over.w f]) ≫
            ((D'.map j₂.hom ⁻¹ᵁ Ui).ι ≫ fD j₂.left) =
          ((D'.map j₁.hom ⁻¹ᵁ Ui).ι ≫ fD j₁.left) ≫ 𝟙 S
        rw [Scheme.Hom.resLE_comp_ι_assoc, hfD, Category.comp_id] }
  have heq_pt : (c'.π.app i₀ ⁻¹ᵁ Ui) = (fC ⁻¹ᵁ U) := by
    change c'.π.app i₀ ⁻¹ᵁ (fD i₀ ⁻¹ᵁ U) = fC ⁻¹ᵁ U
    rw [← Scheme.Hom.comp_preimage, hπD]
  let e_pt : OC.pt ≅ (fC ⁻¹ᵁ U).toScheme := c'.pt.isoOfEq heq_pt
  let a : OC.pt ⟶ X := e_pt.hom ≫ (fC ⁻¹ᵁ U).ι ≫ h
  have ha : OC.π ≫ t = (Functor.const _).map (a ≫ fX) := by
    ext j
    change (c'.π.app j.left).resLE (D'.map j.hom ⁻¹ᵁ Ui) (c'.π.app i₀ ⁻¹ᵁ Ui)
        (by rw [← Scheme.Hom.comp_preimage (c'.π.app j.left), c'.w]) ≫
        ((D'.map j.hom ⁻¹ᵁ Ui).ι ≫ fD j.left) =
      ((c'.pt.isoOfEq heq_pt).hom ≫ (fC ⁻¹ᵁ U).ι ≫ h) ≫ fX
    rw [Scheme.Hom.resLE_comp_ι_assoc, hπD, Category.assoc, Category.assoc, hh]
    exact (Scheme.isoOfEq_hom_ι_assoc c'.pt heq_pt fC).symm
  obtain ⟨j, g0, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    OD t fX OC hOC a ha
  have heq_j : (fD j.left ⁻¹ᵁ U) = (D'.map j.hom ⁻¹ᵁ Ui) := by
    change fD j.left ⁻¹ᵁ U = D'.map j.hom ⁻¹ᵁ (fD i₀ ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, hfD]
  let e_j : (fD j.left ⁻¹ᵁ U).toScheme ≅ OD.obj j := (D'.obj j.left).isoOfEq heq_j
  refine ⟨j.left, j.hom, e_j.hom ≫ g0, ?_, ?_⟩
  · have hπj : (c'.π.app j.left).resLE (fD j.left ⁻¹ᵁ U) (fC ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, hπD]) ≫ e_j.hom =
        e_pt.inv ≫ OC.π.app j := by
      refine (cancel_mono (D'.map j.hom ⁻¹ᵁ Ui).ι).mp ?_
      change ((c'.π.app j.left).resLE (fD j.left ⁻¹ᵁ U) (fC ⁻¹ᵁ U)
          (by rw [← Scheme.Hom.comp_preimage, hπD]) ≫ ((D'.obj j.left).isoOfEq heq_j).hom) ≫
          (D'.map j.hom ⁻¹ᵁ Ui).ι =
        ((c'.pt.isoOfEq heq_pt).inv ≫
          (c'.π.app j.left).resLE (D'.map j.hom ⁻¹ᵁ Ui) (c'.π.app i₀ ⁻¹ᵁ Ui)
            (by rw [← Scheme.Hom.comp_preimage (c'.π.app j.left), c'.w])) ≫
          (D'.map j.hom ⁻¹ᵁ Ui).ι
      rw [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.resLE_comp_ι,
        Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.isoOfEq_inv_ι_assoc]
    rw [← Category.assoc, hπj, Category.assoc, hg1]
    simp [a]
  · rw [Category.assoc, hg2]
    exact Scheme.isoOfEq_hom_ι_assoc (D'.obj j.left) heq_j (fD j.left)

private lemma exists_hom_comp_eq_comp_over_affine (D : Iᵒᵖ ⥤ Over S)
    [hD : ∀ i, IsFinite (D.obj i).hom]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (c : Cone D) (hc : IsLimit c)
    {U : S.Opens} (hU : IsAffineOpen U)
    {i : Iᵒᵖ} (a b : ((D.obj i).hom ⁻¹ᵁ U).toScheme ⟶ X.left)
    (ha : a ≫ X.hom = ((D.obj i).hom ⁻¹ᵁ U).ι ≫ (D.obj i).hom)
    (hb : b ≫ X.hom = ((D.obj i).hom ⁻¹ᵁ U).ι ≫ (D.obj i).hom)
    (hab : (c.π.app i).left.resLE ((D.obj i).hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
      (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ a =
      (c.π.app i).left.resLE ((D.obj i).hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
      (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ b) :
    ∃ (k : Iᵒᵖ) (u : k ⟶ i),
      (D.map u).left.resLE ((D.obj i).hom ⁻¹ᵁ U) ((D.obj k).hom ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, Over.w]) ≫ a =
      (D.map u).left.resLE ((D.obj i).hom ⁻¹ᵁ U) ((D.obj k).hom ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, Over.w]) ≫ b :=
  exists_hom_comp_eq_comp_over_affine_aux (D ⋙ Over.forget S)
    (fun j ↦ (D.obj j).hom) (fun u ↦ Over.w (D.map u)) (fun j ↦ (hD j).toIsAffineHom) X.left X.hom
    ((Over.forget S).mapCone c) (isLimitOfPreserves (Over.forget S) hc)
    c.pt.hom (fun j ↦ cone_π_comp_hom c j) hU a b ha hb hab

private lemma exists_π_app_comp_eq_over_affine (D : Iᵒᵖ ⥤ Over S)
    [hD : ∀ i, IsFinite (D.obj i).hom]
    (X : Over S) [LocallyOfFinitePresentation X.hom]
    (c : Cone D) (hc : IsLimit c)
    {U : S.Opens} (hU : IsAffineOpen U) (i₀ : Iᵒᵖ) (h : c.pt ⟶ X) :
    ∃ (j : Iᵒᵖ) (_ : j ⟶ i₀) (g : ((D.obj j).hom ⁻¹ᵁ U).toScheme ⟶ X.left),
      (c.π.app j).left.resLE ((D.obj j).hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ g =
        (c.pt.hom ⁻¹ᵁ U).ι ≫ h.left ∧
      g ≫ X.hom = ((D.obj j).hom ⁻¹ᵁ U).ι ≫ (D.obj j).hom :=
  exists_π_app_comp_eq_over_affine_aux (D ⋙ Over.forget S)
    (fun j ↦ (D.obj j).hom) (fun u ↦ Over.w (D.map u)) (fun j ↦ (hD j).toIsAffineHom) X.left X.hom
    ((Over.forget S).mapCone c) (isLimitOfPreserves (Over.forget S) hc)
    c.pt.hom (fun j ↦ cone_π_comp_hom c j) hU i₀ h.left (Over.w h)

end FiniteEtaleCofiltered

section ConnectedFiniteEtale

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {S : Scheme.{u}} [ConnectedSpace S]
variable (D : Iᵒᵖ ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] [∀ i, Etale (D.obj i).hom]

/-- Injectivity of the comparison map `colim Hom(D_i, X) → Hom(lim D, X)`. -/
private lemma exists_hom_comp_eq_comp_global (X : Over S) [IsFinite X.hom] [Etale X.hom]
    (c : Cone D) (hc : IsLimit c)
    {i : Iᵒᵖ} (a b : D.obj i ⟶ X) (hab : c.π.app i ≫ a = c.π.app i ≫ b) :
    ∃ (k : Iᵒᵖ) (u : k ⟶ i), D.map u ≫ a = D.map u ≫ b := by
  obtain ⟨s⟩ := (inferInstance : ConnectedSpace S).toNonempty
  obtain ⟨U, hU, hsU⟩ := exists_affineOpen_mem s
  obtain ⟨k, u, hu⟩ := exists_hom_comp_eq_comp_over_affine D X c hc hU
    (((D.obj i).hom ⁻¹ᵁ U).ι ≫ a.left) (((D.obj i).hom ⁻¹ᵁ U).ι ≫ b.left)
    (by rw [Category.assoc, Over.w]) (by rw [Category.assoc, Over.w])
    (by
      rw [Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc]
      exact congrArg ((c.pt.hom ⁻¹ᵁ U).ι ≫ ·) (congr($(hab).left)))
  have hu' : ((D.obj k).hom ⁻¹ᵁ U).ι ≫ (D.map u ≫ a).left =
      ((D.obj k).hom ⁻¹ᵁ U).ι ≫ (D.map u ≫ b).left := by
    simpa [Scheme.Hom.resLE_comp_ι_assoc] using hu
  obtain ⟨K, hKclopen, hKlift, hKdisj⟩ := exists_clopen_eq_locus
    (D.obj k).hom (𝟙 S) X.hom (D.map u ≫ a).left (D.map u ≫ b).left
    (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w])
  have hdisjU : Disjoint (U : Set S) K := hKdisj U hu'
  have hsnotK : s ∉ K := Set.disjoint_left.mp hdisjU hsU
  have hKempty : K = ∅ := by
    rcases isClopen_iff.mp hKclopen with h | h
    · exact h
    · exfalso; exact hsnotK (h.symm ▸ Set.mem_univ s)
  have heq : (D.map u ≫ a).left = (D.map u ≫ b).left := by
    have := hKlift (𝟙 (D.obj k).left) (by rw [hKempty]; exact disjoint_bot_right)
    simpa using this
  refine ⟨k, u, ?_⟩
  ext
  exact heq

/-! ## Section 5: Image stabilization for finite etale systems over a connected base -/

private structure StabilizedImage {J : Type u} [Category.{u} J] {S : Scheme.{u}}
    (D : J ⥤ Over S) (c : Cone D) (i : J) where
  j₀ : J
  u₀ : j₀ ⟶ i
  W : (D.obj i).left.Opens
  hW_eq : (W : Set (D.obj i).left) = Set.range (D.map u₀).left.base
  hW_closed : IsClosedImmersion W.ι
  hW_range : ∀ {k : J} (v : k ⟶ j₀),
    Set.range (D.map (v ≫ u₀)).left.base = (W : Set (D.obj i).left)

omit [IsDirectedOrder I] [Nonempty I] in
private lemma exists_stabilized_image (c : Cone D) (i : Iᵒᵖ) :
    Nonempty (StabilizedImage D c i) := by
  obtain ⟨s⟩ := (inferInstance : ConnectedSpace S).toNonempty
  let Ys : Set (D.obj i).left := (D.obj i).hom.base ⁻¹' {s}
  have hYs_fin : Ys.Finite := (D.obj i).hom.finite_preimage_singleton s
  let P : ℕ → Prop := fun n ↦
    ∃ (j : Iᵒᵖ) (u : j ⟶ i), (Set.range (D.map u).left.base ∩ Ys).ncard = n
  have hP : ∃ n, P n := ⟨_, i, 𝟙 i, rfl⟩
  classical
  let n₀ := Nat.find hP
  obtain ⟨j₀, u₀, hu₀⟩ := Nat.find_spec hP
  have : IsFinite (D.map u₀).left := isFinite_map_left D u₀
  have : Etale (D.map u₀).left := etale_map_left D u₀
  let W : (D.obj i).left.Opens :=
    ⟨Set.range (D.map u₀).left.base, (D.map u₀).left.isOpenMap.isOpen_range⟩
  have hW_cl : IsClosed (Set.range W.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact (D.map u₀).left.isClosedMap.isClosed_range
  have hW_ci : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι hW_cl
  refine ⟨⟨j₀, u₀, W, rfl, hW_ci, ?_⟩⟩
  intro k v
  have : IsFinite (D.map (v ≫ u₀)).left := isFinite_map_left D (v ≫ u₀)
  have : Etale (D.map (v ≫ u₀)).left := etale_map_left D (v ≫ u₀)
  have hsub : Set.range (D.map (v ≫ u₀)).left.base ⊆ (W : Set (D.obj i).left) := by
    change Set.range (D.map (v ≫ u₀)).left.base ⊆ Set.range (D.map u₀).left.base
    have hcomp : (D.map (v ≫ u₀)).left = (D.map v).left ≫ (D.map u₀).left := by
      rw [D.map_comp]; rfl
    rw [hcomp]
    exact Set.range_comp_subset_range (D.map v).left.base (D.map u₀).left.base
  have hsub_s : Set.range (D.map (v ≫ u₀)).left.base ∩ Ys ⊆
      Set.range (D.map u₀).left.base ∩ Ys :=
    Set.inter_subset_inter_left Ys hsub
  have hle_ncard : n₀ ≤ (Set.range (D.map (v ≫ u₀)).left.base ∩ Ys).ncard :=
    Nat.find_min' hP ⟨k, v ≫ u₀, rfl⟩
  have heq_s : Set.range (D.map (v ≫ u₀)).left.base ∩ Ys =
      Set.range (D.map u₀).left.base ∩ Ys :=
    Set.eq_of_subset_of_ncard_le hsub_s (hu₀.symm ▸ hle_ncard)
      (hYs_fin.subset Set.inter_subset_right)
  let diff : Set (D.obj i).left := (W : Set (D.obj i).left) \ Set.range (D.map (v ≫ u₀)).left.base
  have hdiff_clopen : IsClopen diff := by
    have h1 : IsClopen (W : Set (D.obj i).left) :=
      ⟨(D.map u₀).left.isClosedMap.isClosed_range, (D.map u₀).left.isOpenMap.isOpen_range⟩
    have h2 : IsClopen (Set.range (D.map (v ≫ u₀)).left.base) :=
      ⟨(D.map (v ≫ u₀)).left.isClosedMap.isClosed_range,
       (D.map (v ≫ u₀)).left.isOpenMap.isOpen_range⟩
    exact h1.diff h2
  have himg_clopen : IsClopen ((D.obj i).hom.base '' diff) :=
    ⟨(D.obj i).hom.isClosedMap _ hdiff_clopen.isClosed,
     (D.obj i).hom.isOpenMap _ hdiff_clopen.isOpen⟩
  have hs_not : s ∉ (D.obj i).hom.base '' diff := by
    rintro ⟨y, ⟨hyW, hynot⟩, hys⟩
    have hy_in : y ∈ Set.range (D.map u₀).left.base ∩ Ys := ⟨hyW, hys⟩
    rw [← heq_s] at hy_in
    exact hynot hy_in.1
  have himg_empty : (D.obj i).hom.base '' diff = ∅ := by
    rcases isClopen_iff.mp himg_clopen with h | h
    · exact h
    · exfalso; exact hs_not (h.symm ▸ Set.mem_univ s)
  have hdiff_empty : diff = ∅ := Set.image_eq_empty.mp himg_empty
  exact Set.Subset.antisymm hsub (Set.sdiff_eq_empty.mp hdiff_empty)

end ConnectedFiniteEtale

namespace StabilizedImage

variable {J : Type u} [Category.{u} J] {S : Scheme.{u}}
variable {D : J ⥤ Over S} {c : Cone D} {i : J} (st : StabilizedImage D c i)

private noncomputable def hom : st.W.toScheme ⟶ S :=
  st.W.ι ≫ (D.obj i).hom

private lemma isFinite_hom [IsFinite (D.obj i).hom] : IsFinite st.hom := by
  have := st.hW_closed
  dsimp [hom]; infer_instance

private lemma etale_hom [Etale (D.obj i).hom] : Etale st.hom := by
  dsimp [hom]; infer_instance

private noncomputable def proj {k : J} (v : k ⟶ st.j₀) :
    (D.obj k).left ⟶ st.W.toScheme :=
  IsOpenImmersion.lift st.W.ι (D.map (v ≫ st.u₀)).left (by
    rw [Scheme.Opens.range_ι, st.hW_range v])

private lemma proj_ι {k : J} (v : k ⟶ st.j₀) :
    st.proj v ≫ st.W.ι = (D.map (v ≫ st.u₀)).left :=
  IsOpenImmersion.lift_fac _ _ _

private lemma proj_hom {k : J} (v : k ⟶ st.j₀) :
    st.proj v ≫ st.hom = (D.obj k).hom := by
  rw [hom, ← Category.assoc, proj_ι, Over.w]

private lemma surjective_proj {k : J} (v : k ⟶ st.j₀) : Surjective (st.proj v) := by
  rw [surjective_iff]
  intro y
  have hy : st.W.ι.base y ∈ (st.W : Set (D.obj i).left) := y.2
  rw [← st.hW_range v] at hy
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, st.W.ι.injective ?_⟩
  change (st.proj v ≫ st.W.ι).base x = st.W.ι.base y
  rw [proj_ι, hx]

private lemma isFinite_proj [∀ j, IsFinite (D.obj j).hom] {k : J} (v : k ⟶ st.j₀) :
    IsFinite (st.proj v) := by
  have := st.isFinite_hom
  have : IsSeparated st.hom := @IsSeparated.of_isAffineHom _ _ st.hom inferInstance
  have : IsFinite (st.proj v ≫ st.hom) := by
    rw [proj_hom]; infer_instance
  exact IsFinite.of_comp (st.proj v) st.hom

private lemma etale_proj [∀ j, Etale (D.obj j).hom] {k : J} (v : k ⟶ st.j₀) :
    Etale (st.proj v) := by
  have := st.etale_hom
  have : Etale (st.proj v ≫ st.hom) := by
    rw [proj_hom]; infer_instance
  exact Etale.of_comp (f := st.proj v) st.hom

private noncomputable def limitProj : c.pt.left ⟶ st.W.toScheme :=
  IsOpenImmersion.lift st.W.ι (c.π.app i).left (by
    rw [Scheme.Opens.range_ι, st.hW_eq]
    have hw : (c.π.app st.j₀).left ≫ (D.map st.u₀).left = (c.π.app i).left :=
      congr($(c.w st.u₀).left)
    rw [← hw]
    exact Set.range_comp_subset_range (c.π.app st.j₀).left.base (D.map st.u₀).left.base)

private lemma limitProj_ι : st.limitProj ≫ st.W.ι = (c.π.app i).left :=
  IsOpenImmersion.lift_fac _ _ _

private lemma limitProj_hom : st.limitProj ≫ st.hom = c.pt.hom := by
  rw [hom, ← Category.assoc, limitProj_ι, cone_π_comp_hom]

private lemma π_comp_proj {k : J} (v : k ⟶ st.j₀) :
    (c.π.app k).left ≫ st.proj v = st.limitProj := by
  rw [← cancel_mono st.W.ι, Category.assoc, proj_ι, limitProj_ι]
  exact congr($(c.w (v ≫ st.u₀)).left)

private lemma map_comp_proj {k₁ k₂ : J} (w : k₁ ⟶ k₂) (v : k₂ ⟶ st.j₀) :
    (D.map w).left ≫ st.proj v = st.proj (w ≫ v) := by
  rw [← cancel_mono st.W.ι, Category.assoc, proj_ι, proj_ι, Category.assoc]
  simp only [D.map_comp, Over.comp_left]

end StabilizedImage

/-! ## Section 6: Surjectivity of the comparison map via clopen descent locus -/

section Surjectivity

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {S : Scheme.{u}} [ConnectedSpace S]
variable (D : Iᵒᵖ ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] [∀ i, Etale (D.obj i).hom]

private lemma exists_π_app_comp_eq_global (X : Over S) [IsFinite X.hom] [Etale X.hom]
    (c : Cone D) (hc : IsLimit c) (h : c.pt ⟶ X) :
    ∃ (k : Iᵒᵖ) (g : D.obj k ⟶ X), c.π.app k ≫ g = h := by
  obtain ⟨s⟩ := (inferInstance : ConnectedSpace S).toNonempty
  obtain ⟨Us, hUs, hsUs⟩ := exists_affineOpen_mem s
  let iInit : Iᵒᵖ := .op (Classical.arbitrary I)
  obtain ⟨i₀, _, hs_loc, hs_fac, hs_hom⟩ :=
    exists_π_app_comp_eq_over_affine D X c hc hUs iInit h
  obtain ⟨st0⟩ := exists_stabilized_image D c i₀
  have : IsFinite st0.hom := st0.isFinite_hom
  have : Etale st0.hom := st0.etale_hom
  let HasLocalDesc : S.Opens → Prop := fun V ↦
    ∃ g : (st0.hom ⁻¹ᵁ V).toScheme ⟶ X.left,
      g ≫ X.hom = (st0.hom ⁻¹ᵁ V).ι ≫ st0.hom ∧
      st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ g =
      (c.pt.hom ⁻¹ᵁ V).ι ≫ h.left
  have hDesc_uniq : ∀ (V : S.Opens) (g₁ g₂ : (st0.hom ⁻¹ᵁ V).toScheme ⟶ X.left),
      g₁ ≫ X.hom = (st0.hom ⁻¹ᵁ V).ι ≫ st0.hom →
      g₂ ≫ X.hom = (st0.hom ⁻¹ᵁ V).ι ≫ st0.hom →
      st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ g₁ =
        (c.pt.hom ⁻¹ᵁ V).ι ≫ h.left →
      st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ g₂ =
        (c.pt.hom ⁻¹ᵁ V).ι ≫ h.left →
      g₁ = g₂ := by
    intro V g₁ g₂ hg₁_hom hg₂_hom hg₁_fac hg₂_fac
    let 𝒜 := {W : S.Opens // IsAffineOpen W ∧ W ≤ V}
    let 𝒰V : (st0.hom ⁻¹ᵁ V).toScheme.OpenCover :=
      (st0.hom ⁻¹ᵁ V).toScheme.openCoverOfIsOpenCover
        (fun W : 𝒜 ↦ (st0.hom ⁻¹ᵁ V).ι ⁻¹ᵁ (st0.hom ⁻¹ᵁ W.1))
        (.mk (by
          rw [eq_top_iff]
          intro x _
          obtain ⟨W, hW, hxW, hWV⟩ := exists_affineOpen_mem_le V x.2
          exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWV⟩, hxW⟩))
    refine 𝒰V.hom_ext _ _ fun W ↦ ?_
    let ιWV : (st0.hom ⁻¹ᵁ W.1).toScheme ⟶ (st0.hom ⁻¹ᵁ V).toScheme :=
      st0.W.toScheme.homOfLE (st0.hom.preimage_mono W.2.2)
    have hfactor : ∃ e : 𝒰V.X W ⟶ (st0.hom ⁻¹ᵁ W.1).toScheme, e ≫ ιWV = 𝒰V.f W := by
      refine ⟨(st0.hom ⁻¹ᵁ V).ι.resLE (st0.hom ⁻¹ᵁ W.1) _ le_rfl, ?_⟩
      refine (cancel_mono (st0.hom ⁻¹ᵁ V).ι).mp ?_
      dsimp [ιWV, 𝒰V, Scheme.openCoverOfIsOpenCover]
      simp
    obtain ⟨e, he⟩ := hfactor
    rw [← he, Category.assoc, Category.assoc]
    congr 1
    let π0 : ((D.obj st0.j₀).hom ⁻¹ᵁ W.1).toScheme ⟶ (st0.hom ⁻¹ᵁ W.1).toScheme :=
      (st0.proj (𝟙 st0.j₀)).resLE (st0.hom ⁻¹ᵁ W.1) ((D.obj st0.j₀).hom ⁻¹ᵁ W.1)
        (by rw [← Scheme.Hom.comp_preimage, st0.proj_hom])
    obtain ⟨k, v, hv⟩ := exists_hom_comp_eq_comp_over_affine D X c hc W.2.1
      (π0 ≫ ιWV ≫ g₁) (π0 ≫ ιWV ≫ g₂)
      (by
        rw [Category.assoc, Category.assoc, hg₁_hom]
        simp only [π0, ιWV, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, st0.proj_hom])
      (by
        rw [Category.assoc, Category.assoc, hg₂_hom]
        simp only [π0, ιWV, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, st0.proj_hom])
      (by
        have hcomp : (c.π.app st0.j₀).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) (c.pt.hom ⁻¹ᵁ W.1)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ π0 ≫ ιWV =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono W.2.2) ≫
            st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
              (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ V).ι]
          simp [π0, ιWV, st0.π_comp_proj]
        calc (c.π.app st0.j₀).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) (c.pt.hom ⁻¹ᵁ W.1)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ π0 ≫ ιWV ≫ g₁
            = ((c.π.app st0.j₀).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) (c.pt.hom ⁻¹ᵁ W.1)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ π0 ≫ ιWV) ≫ g₁ := by
              simp only [Category.assoc]
          _ = c.pt.left.homOfLE (c.pt.hom.preimage_mono W.2.2) ≫
              (st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
                (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ g₁) := by
              rw [hcomp, Category.assoc]
          _ = c.pt.left.homOfLE (c.pt.hom.preimage_mono W.2.2) ≫
              (st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
                (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ g₂) := by
              rw [hg₁_fac, hg₂_fac]
          _ = ((c.π.app st0.j₀).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) (c.pt.hom ⁻¹ᵁ W.1)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ π0 ≫ ιWV) ≫ g₂ := by
              rw [← Category.assoc, ← hcomp]
          _ = (c.π.app st0.j₀).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) (c.pt.hom ⁻¹ᵁ W.1)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ π0 ≫ ιWV ≫ g₂ := by
              simp only [Category.assoc])
    let πk : ((D.obj k).hom ⁻¹ᵁ W.1).toScheme ⟶ (st0.hom ⁻¹ᵁ W.1).toScheme :=
      (st0.proj v).resLE (st0.hom ⁻¹ᵁ W.1) ((D.obj k).hom ⁻¹ᵁ W.1)
        (by rw [← Scheme.Hom.comp_preimage, st0.proj_hom])
    have hπk_eq : (D.map v).left.resLE ((D.obj st0.j₀).hom ⁻¹ᵁ W.1) ((D.obj k).hom ⁻¹ᵁ W.1)
        (by rw [← Scheme.Hom.comp_preimage, Over.w]) ≫ π0 = πk := by
      rw [← cancel_mono (st0.hom ⁻¹ᵁ W.1).ι]
      simp [π0, πk, st0.map_comp_proj]
    have hv' : πk ≫ (ιWV ≫ g₁) = πk ≫ (ιWV ≫ g₂) := by
      simpa only [← Category.assoc, hπk_eq] using hv
    have : IsFinite (st0.proj v) := st0.isFinite_proj v
    have : Etale (st0.proj v) := st0.etale_proj v
    have : Surjective (st0.proj v) := st0.surjective_proj v
    have : EffectiveEpi πk := effectiveEpi_resLE_of_surj_fin_etale
      (st0.proj v) (D.obj k).hom st0.hom (st0.proj_hom v) W.1
    exact (cancel_epi πk).mp hv'
  let G : Set S := {t : S | ∃ V : S.Opens, t ∈ V ∧ HasLocalDesc V}
  have hsG : s ∈ G := by
    refine ⟨Us, hsUs, ?_⟩
    let g0 : (st0.hom ⁻¹ᵁ Us).toScheme ⟶ X.left :=
      st0.W.ι.resLE ((D.obj i₀).hom ⁻¹ᵁ Us) (st0.hom ⁻¹ᵁ Us)
        (by rw [← Scheme.Hom.comp_preimage]; rfl) ≫ hs_loc
    refine ⟨g0, ?_, ?_⟩
    · rw [Category.assoc, hs_hom, Scheme.Hom.resLE_comp_ι_assoc]
      rfl
    · rw [← Category.assoc]
      have hcomp : st0.limitProj.resLE (st0.hom ⁻¹ᵁ Us) (c.pt.hom ⁻¹ᵁ Us)
          (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫
          st0.W.ι.resLE ((D.obj i₀).hom ⁻¹ᵁ Us) (st0.hom ⁻¹ᵁ Us)
            (by rw [← Scheme.Hom.comp_preimage]; rfl) =
          (c.π.app i₀).left.resLE ((D.obj i₀).hom ⁻¹ᵁ Us) (c.pt.hom ⁻¹ᵁ Us)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) := by
        rw [← cancel_mono ((D.obj i₀).hom ⁻¹ᵁ Us).ι]
        simp [st0.limitProj_ι]
      rw [hcomp, hs_fac]
  have hGopen : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨V, htV, hV⟩
    exact ⟨V, fun t' ht' ↦ ⟨V, ht', hV⟩, V.isOpen, htV⟩
  have hGclosed : IsClosed G := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨U, hU, htU⟩ := exists_affineOpen_mem t
    obtain ⟨j, u₁, hU_loc, hU_fac, hU_hom⟩ :=
      exists_π_app_comp_eq_over_affine D X c hc hU st0.j₀ h
    obtain ⟨stj⟩ := exists_stabilized_image D c j
    have : IsFinite stj.hom := stj.isFinite_hom
    have : Etale stj.hom := stj.etale_hom
    let q : stj.W.toScheme ⟶ st0.W.toScheme :=
      IsOpenImmersion.lift st0.W.ι (stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left) (by
        rw [Scheme.Opens.range_ι]
        have hcomp : stj.proj (𝟙 stj.j₀) ≫ stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left =
            (D.map ((stj.u₀ ≫ u₁) ≫ st0.u₀)).left := by
          rw [← Category.assoc, stj.proj_ι, Category.id_comp, Category.assoc]
          simp only [D.map_comp, Over.comp_left]
        have hsub : Set.range (stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left).base =
            Set.range (D.map ((stj.u₀ ≫ u₁) ≫ st0.u₀)).left.base := by
          rw [← hcomp]
          change Set.range (stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left).base =
            Set.range ((stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left).base ∘ (stj.proj (𝟙 stj.j₀)).base)
          exact ((stj.surjective_proj (𝟙 stj.j₀)).surj.range_comp _).symm
        rw [hsub, st0.hW_range (stj.u₀ ≫ u₁)])
    have hq_ι : q ≫ st0.W.ι = stj.W.ι ≫ (D.map (u₁ ≫ st0.u₀)).left :=
      IsOpenImmersion.lift_fac _ _ _
    have hq_hom : q ≫ st0.hom = stj.hom := by
      rw [StabilizedImage.hom, ← Category.assoc, hq_ι, Category.assoc, Over.w]
      rfl
    have hproj_q : ∀ {k : Iᵒᵖ} (v : k ⟶ stj.j₀),
        stj.proj v ≫ q = st0.proj (v ≫ stj.u₀ ≫ u₁) := by
      intro k v
      rw [← cancel_mono st0.W.ι, Category.assoc, hq_ι, ← Category.assoc, stj.proj_ι,
        st0.proj_ι, Category.assoc, Category.assoc]
      simp only [D.map_comp, Over.comp_left, Category.assoc]
    have hlim_q : stj.limitProj ≫ q = st0.limitProj := by
      rw [← cancel_mono st0.W.ι, Category.assoc, hq_ι, ← Category.assoc, stj.limitProj_ι,
        st0.limitProj_ι]
      exact congr($(c.w (u₁ ≫ st0.u₀)).left)
    have : Surjective q := by
      have hcomp := hproj_q (𝟙 stj.j₀)
      rw [surjective_iff]
      intro y
      obtain ⟨x, hx⟩ := (st0.surjective_proj (𝟙 stj.j₀ ≫ stj.u₀ ≫ u₁)).surj y
      refine ⟨(stj.proj (𝟙 stj.j₀)).base x, ?_⟩
      change (stj.proj (𝟙 stj.j₀) ≫ q).base x = y
      rw [hcomp, hx]
    have : IsFinite q := by
      have : IsSeparated st0.hom := @IsSeparated.of_isAffineHom _ _ st0.hom inferInstance
      have : IsFinite (q ≫ st0.hom) := by rw [hq_hom]; infer_instance
      exact IsFinite.of_comp q st0.hom
    have : Etale q := by
      have : Etale (q ≫ st0.hom) := by rw [hq_hom]; infer_instance
      exact Etale.of_comp (f := q) st0.hom
    let qU : (stj.hom ⁻¹ᵁ U).toScheme ⟶ (st0.hom ⁻¹ᵁ U).toScheme :=
      q.resLE (st0.hom ⁻¹ᵁ U) (stj.hom ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hq_hom])
    let hU' : (stj.hom ⁻¹ᵁ U).toScheme ⟶ X.left :=
      stj.W.ι.resLE ((D.obj j).hom ⁻¹ᵁ U) (stj.hom ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage]; rfl) ≫ hU_loc
    have hhU'_hom : hU' ≫ X.hom = (stj.hom ⁻¹ᵁ U).ι ≫ stj.hom := by
      rw [Category.assoc, hU_hom, Scheme.Hom.resLE_comp_ι_assoc]
      rfl
    have hhU'_fac : stj.limitProj.resLE (stj.hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) ≫ hU' =
        (c.pt.hom ⁻¹ᵁ U).ι ≫ h.left := by
      rw [← Category.assoc]
      have hcomp : stj.limitProj.resLE (stj.hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
          (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) ≫
          stj.W.ι.resLE ((D.obj j).hom ⁻¹ᵁ U) (stj.hom ⁻¹ᵁ U)
            (by rw [← Scheme.Hom.comp_preimage]; rfl) =
          (c.π.app j).left.resLE ((D.obj j).hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) := by
        rw [← cancel_mono ((D.obj j).hom ⁻¹ᵁ U).ι]
        simp [stj.limitProj_ι]
      rw [hcomp, hU_fac]
    let Z := pullback qU qU
    let fZ : Z ⟶ U.toScheme := pullback.fst qU qU ≫ (stj.hom ∣_ U)
    have hpb_j : IsPullback (stj.hom ∣_ U) (stj.hom ⁻¹ᵁ U).ι U.ι stj.hom :=
      isPullback_morphismRestrict stj.hom U
    have : IsFinite (stj.hom ∣_ U) := MorphismProperty.of_isPullback hpb_j.flip inferInstance
    have : Etale (stj.hom ∣_ U) := MorphismProperty.of_isPullback hpb_j.flip inferInstance
    have heq_qU : q ⁻¹ᵁ (st0.hom ⁻¹ᵁ U) = stj.hom ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, hq_hom]
    have hqU_eq : qU = (stj.W.toScheme.isoOfEq heq_qU).inv ≫ (q ∣_ (st0.hom ⁻¹ᵁ U)) := by
      rw [← cancel_mono (st0.hom ⁻¹ᵁ U).ι]; simp [qU, Scheme.isoOfEq_inv_ι_assoc]
    have hpb_q : IsPullback (q ∣_ (st0.hom ⁻¹ᵁ U)) (q ⁻¹ᵁ (st0.hom ⁻¹ᵁ U)).ι (st0.hom ⁻¹ᵁ U).ι q :=
      isPullback_morphismRestrict q (st0.hom ⁻¹ᵁ U)
    have : IsFinite (q ∣_ (st0.hom ⁻¹ᵁ U)) :=
      MorphismProperty.of_isPullback hpb_q.flip inferInstance
    have : Etale (q ∣_ (st0.hom ⁻¹ᵁ U)) :=
      MorphismProperty.of_isPullback hpb_q.flip inferInstance
    have : IsFinite qU := by rw [hqU_eq]; infer_instance
    have : Etale qU := by rw [hqU_eq]; infer_instance
    have : IsFinite (pullback.fst qU qU) := inferInstance
    have : Etale (pullback.fst qU qU) := inferInstance
    have : IsFinite fZ := inferInstance
    have : Etale fZ := inferInstance
    let a₁ : Z ⟶ X.left := pullback.fst qU qU ≫ hU'
    let a₂ : Z ⟶ X.left := pullback.snd qU qU ≫ hU'
    have ha₁ : a₁ ≫ X.hom = fZ ≫ U.ι := by
      dsimp [a₁, fZ]
      rw [Category.assoc, hhU'_hom, Category.assoc, morphismRestrict_ι]
    have ha₂ : a₂ ≫ X.hom = fZ ≫ U.ι := by
      dsimp [a₂, fZ]
      rw [Category.assoc, hhU'_hom, ← morphismRestrict_ι]
      have hcomm : qU ≫ (st0.hom ∣_ U) = stj.hom ∣_ U := by
        rw [← cancel_mono U.ι]
        simp [qU, hq_hom]
      calc pullback.snd qU qU ≫ (stj.hom ∣_ U) ≫ U.ι
          = (pullback.snd qU qU ≫ qU) ≫ (st0.hom ∣_ U) ≫ U.ι := by
            rw [← hcomm, Category.assoc, Category.assoc]
        _ = (pullback.fst qU qU ≫ qU) ≫ (st0.hom ∣_ U) ≫ U.ι := by
            rw [pullback.condition]
        _ = (pullback.fst qU qU ≫ (stj.hom ∣_ U)) ≫ U.ι := by
            rw [Category.assoc, ← Category.assoc qU, hcomm, Category.assoc]
    obtain ⟨K, hKclopen, hKlift, hKdisj⟩ :=
      exists_clopen_eq_locus fZ U.ι X.hom a₁ a₂ ha₁ ha₂
    have ht_in_K : (⟨t, htU⟩ : U.toScheme) ∈ K := by
      by_contra ht_not_K
      let V' : U.toScheme.Opens := ⟨Kᶜ, hKclopen.isClosed.isOpen_compl⟩
      let V : S.Opens := U.ι ''ᵁ V'
      have hVU : V ≤ U := U.ι_image_le V'
      have htV : t ∈ V := ⟨⟨t, htU⟩, ht_not_K, rfl⟩
      let qV : (stj.hom ⁻¹ᵁ V).toScheme ⟶ (st0.hom ⁻¹ᵁ V).toScheme :=
        q.resLE (st0.hom ⁻¹ᵁ V) (stj.hom ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq_hom])
      let hV' : (stj.hom ⁻¹ᵁ V).toScheme ⟶ X.left :=
        stj.W.toScheme.homOfLE (stj.hom.preimage_mono hVU) ≫ hU'
      have : EffectiveEpi qV := effectiveEpi_resLE_of_surj_fin_etale
        q stj.hom st0.hom hq_hom V
      have hcoeq : ∀ {T : Scheme.{u}} (g₁ g₂ : T ⟶ (stj.hom ⁻¹ᵁ V).toScheme),
          g₁ ≫ qV = g₂ ≫ qV → g₁ ≫ hV' = g₂ ≫ hV' := by
        intro T g₁ g₂ hg
        let ιj : (stj.hom ⁻¹ᵁ V).toScheme ⟶ (stj.hom ⁻¹ᵁ U).toScheme :=
          stj.W.toScheme.homOfLE (stj.hom.preimage_mono hVU)
        let ι0 : (st0.hom ⁻¹ᵁ V).toScheme ⟶ (st0.hom ⁻¹ᵁ U).toScheme :=
          st0.W.toScheme.homOfLE (st0.hom.preimage_mono hVU)
        have hsq : qV ≫ ι0 = ιj ≫ qU := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ U).ι]
          simp [qV, qU, ι0, ιj]
        have hlift_eq : (g₁ ≫ ιj) ≫ qU = (g₂ ≫ ιj) ≫ qU := by
          rw [Category.assoc, Category.assoc, ← hsq, ← Category.assoc, ← Category.assoc, hg]
        let m : T ⟶ Z := pullback.lift (g₁ ≫ ιj) (g₂ ≫ ιj) hlift_eq
        have hdisj : Disjoint (Set.range (m ≫ fZ).base) K := by
          rw [Set.disjoint_left]
          rintro y ⟨x, rfl⟩ hyK
          have hyV : U.ι.base ((m ≫ fZ).base x) ∈ V := by
            change (m ≫ fZ ≫ U.ι).base x ∈ V
            have hmf : m ≫ fZ ≫ U.ι = g₁ ≫ (stj.hom ⁻¹ᵁ V).ι ≫ stj.hom := by
              dsimp [m, fZ]
              rw [Category.assoc (pullback.fst qU qU), morphismRestrict_ι,
                pullback.lift_fst_assoc, Category.assoc, Scheme.homOfLE_ι_assoc]
            rw [hmf]
            exact (g₁.base x).2
          obtain ⟨y', hy'K, hy'eq⟩ := hyV
          have : y' = (m ≫ fZ).base x := U.ι.injective hy'eq
          exact hy'K (this ▸ hyK)
        have hma := hKlift m hdisj
        dsimp [m, a₁, a₂, hV', ιj] at hma ⊢
        rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at hma
        simpa only [Category.assoc] using hma
      let gV : (st0.hom ⁻¹ᵁ V).toScheme ⟶ X.left := EffectiveEpi.desc qV hV' hcoeq
      have hgV_hom : gV ≫ X.hom = (st0.hom ⁻¹ᵁ V).ι ≫ st0.hom := by
        refine (cancel_epi qV).mp ?_
        rw [← Category.assoc, EffectiveEpi.fac]
        dsimp [hV', qV]
        rw [Category.assoc, hhU'_hom, Scheme.homOfLE_ι_assoc,
          Scheme.Hom.resLE_comp_ι_assoc, hq_hom]
      have hgV_fac : st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
          (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ gV =
          (c.pt.hom ⁻¹ᵁ V).ι ≫ h.left := by
        have hcomp : stj.limitProj.resLE (stj.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
            (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) ≫ qV =
            st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
              (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ V).ι]
          simp [qV, hlim_q]
        rw [← hcomp, Category.assoc, EffectiveEpi.fac]
        dsimp [hV']
        have hcomp2 : stj.limitProj.resLE (stj.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
            (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) ≫
            stj.W.toScheme.homOfLE (stj.hom.preimage_mono hVU) =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono hVU) ≫
            stj.limitProj.resLE (stj.hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
              (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) := by
          rw [← cancel_mono (stj.hom ⁻¹ᵁ U).ι]
          simp
        rw [← Category.assoc, hcomp2, Category.assoc, hhU'_fac, ← Category.assoc,
          Scheme.homOfLE_ι]
      exact ht ⟨V, htV, gV, hgV_hom, hgV_fac⟩
    let Kopen : U.toScheme.Opens := ⟨K, hKclopen.isOpen⟩
    let O : S.Opens := U.ι ''ᵁ Kopen
    refine ⟨O, ?_, O.isOpen, ⟨⟨t, htU⟩, ht_in_K, rfl⟩⟩
    rintro y ⟨y', hy'K, rfl⟩ ⟨V, hyV, gV, hgV_hom, hgV_fac⟩
    obtain ⟨W, hW, hyW, hWUV⟩ := exists_affineOpen_mem_le (U ⊓ V) ⟨y'.2, hyV⟩
    have hWU : W ≤ U := hWUV.trans inf_le_left
    have hWV : W ≤ V := hWUV.trans inf_le_right
    let ιjWU : (stj.hom ⁻¹ᵁ W).toScheme ⟶ (stj.hom ⁻¹ᵁ U).toScheme :=
      stj.W.toScheme.homOfLE (stj.hom.preimage_mono hWU)
    let ι0WV : (st0.hom ⁻¹ᵁ W).toScheme ⟶ (st0.hom ⁻¹ᵁ V).toScheme :=
      st0.W.toScheme.homOfLE (st0.hom.preimage_mono hWV)
    let qW : (stj.hom ⁻¹ᵁ W).toScheme ⟶ (st0.hom ⁻¹ᵁ W).toScheme :=
      q.resLE (st0.hom ⁻¹ᵁ W) (stj.hom ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, hq_hom])
    let πj0 : ((D.obj stj.j₀).hom ⁻¹ᵁ W).toScheme ⟶ (stj.hom ⁻¹ᵁ W).toScheme :=
      (stj.proj (𝟙 stj.j₀)).resLE (stj.hom ⁻¹ᵁ W) ((D.obj stj.j₀).hom ⁻¹ᵁ W)
        (by rw [← Scheme.Hom.comp_preimage, stj.proj_hom])
    obtain ⟨k, v, hv⟩ := exists_hom_comp_eq_comp_over_affine D X c hc hW
      (πj0 ≫ ιjWU ≫ hU') (πj0 ≫ qW ≫ ι0WV ≫ gV)
      (by
        rw [Category.assoc, Category.assoc, hhU'_hom]
        simp only [πj0, ιjWU, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, stj.proj_hom])
      (by
        rw [Category.assoc, Category.assoc, Category.assoc, hgV_hom]
        simp only [πj0, qW, ι0WV, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, hq_hom,
          stj.proj_hom])
      (by
        have hL : (c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ ιjWU =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono hWU) ≫
            stj.limitProj.resLE (stj.hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
              (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) := by
          rw [← cancel_mono (stj.hom ⁻¹ᵁ U).ι]
          simp [πj0, ιjWU, stj.π_comp_proj]
        have hR : (c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
            (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ qW ≫ ι0WV =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono hWV) ≫
            st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
              (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ V).ι]
          simp only [πj0, qW, ι0WV, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι,
            Scheme.Hom.resLE_comp_ι_assoc, Category.assoc]
          rw [← Category.assoc (c.π.app stj.j₀).left, stj.π_comp_proj, hlim_q,
            Scheme.homOfLE_ι_assoc]
        calc (c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ ιjWU ≫ hU'
            = ((c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ ιjWU) ≫ hU' := by
              simp only [Category.assoc]
          _ = c.pt.left.homOfLE (c.pt.hom.preimage_mono hWU) ≫
              (stj.limitProj.resLE (stj.hom ⁻¹ᵁ U) (c.pt.hom ⁻¹ᵁ U)
                (by rw [← Scheme.Hom.comp_preimage, stj.limitProj_hom]) ≫ hU') := by
              rw [hL, Category.assoc]
          _ = (c.pt.hom ⁻¹ᵁ W).ι ≫ h.left := by
              rw [hhU'_fac, Scheme.homOfLE_ι_assoc]
          _ = c.pt.left.homOfLE (c.pt.hom.preimage_mono hWV) ≫
              (st0.limitProj.resLE (st0.hom ⁻¹ᵁ V) (c.pt.hom ⁻¹ᵁ V)
                (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ gV) := by
              rw [hgV_fac, Scheme.homOfLE_ι_assoc]
          _ = ((c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ qW ≫ ι0WV) ≫ gV := by
              rw [← Category.assoc, ← hR]
          _ = (c.π.app stj.j₀).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) (c.pt.hom ⁻¹ᵁ W)
                (by rw [← Scheme.Hom.comp_preimage, cone_π_comp_hom]) ≫ πj0 ≫ qW ≫ ι0WV ≫ gV := by
              simp only [Category.assoc])
    let πjk : ((D.obj k).hom ⁻¹ᵁ W).toScheme ⟶ (stj.hom ⁻¹ᵁ W).toScheme :=
      (stj.proj v).resLE (stj.hom ⁻¹ᵁ W) ((D.obj k).hom ⁻¹ᵁ W)
        (by rw [← Scheme.Hom.comp_preimage, stj.proj_hom])
    have hπjk : (D.map v).left.resLE ((D.obj stj.j₀).hom ⁻¹ᵁ W) ((D.obj k).hom ⁻¹ᵁ W)
        (by rw [← Scheme.Hom.comp_preimage, Over.w]) ≫ πj0 = πjk := by
      rw [← cancel_mono (stj.hom ⁻¹ᵁ W).ι]
      simp [πj0, πjk, stj.map_comp_proj]
    have hv' : πjk ≫ (ιjWU ≫ hU') = πjk ≫ (qW ≫ ι0WV ≫ gV) := by
      simpa only [← Category.assoc, hπjk] using hv
    have : IsFinite (stj.proj v) := stj.isFinite_proj v
    have : Etale (stj.proj v) := stj.etale_proj v
    have : Surjective (stj.proj v) := stj.surjective_proj v
    have : EffectiveEpi πjk := effectiveEpi_resLE_of_surj_fin_etale
      (stj.proj v) (D.obj k).hom stj.hom (stj.proj_hom v) W
    have hW_eq : ιjWU ≫ hU' = qW ≫ ι0WV ≫ gV := (cancel_epi πjk).mp hv'
    let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ W
    have hZ_eq : (fZ ⁻¹ᵁ W').ι ≫ a₁ = (fZ ⁻¹ᵁ W').ι ≫ a₂ := by
      let m₁ : (fZ ⁻¹ᵁ W').toScheme ⟶ (stj.hom ⁻¹ᵁ W).toScheme :=
        IsOpenImmersion.lift ιjWU ((fZ ⁻¹ᵁ W').ι ≫ pullback.fst qU qU) (by
          rintro z ⟨x, rfl⟩
          have hx : U.ι.base (fZ.base x.1) ∈ W := x.2
          have hx' : (stj.hom ⁻¹ᵁ U).ι.base ((pullback.fst qU qU).base x.1) ∈ stj.hom ⁻¹ᵁ W := by
            change stj.hom.base ((stj.hom ⁻¹ᵁ U).ι.base ((pullback.fst qU qU).base x.1)) ∈ W
            have h1 : pullback.fst qU qU ≫ (stj.hom ⁻¹ᵁ U).ι ≫ stj.hom = fZ ≫ U.ι := by
              dsimp [fZ]; rw [Category.assoc, morphismRestrict_ι]
            have h1x := congr($(h1).base x.1)
            exact h1x.symm ▸ hx
          refine ⟨⟨((stj.hom ⁻¹ᵁ U).ι).base ((pullback.fst qU qU).base x.1), hx'⟩, ?_⟩
          apply (stj.hom ⁻¹ᵁ U).ι.injective
          change (ιjWU ≫ (stj.hom ⁻¹ᵁ U).ι).base _ = _
          rw [Scheme.homOfLE_ι]
          rfl)
      let m₂ : (fZ ⁻¹ᵁ W').toScheme ⟶ (stj.hom ⁻¹ᵁ W).toScheme :=
        IsOpenImmersion.lift ιjWU ((fZ ⁻¹ᵁ W').ι ≫ pullback.snd qU qU) (by
          rintro z ⟨x, rfl⟩
          have hx : U.ι.base (fZ.base x.1) ∈ W := x.2
          have h1 : pullback.snd qU qU ≫ (stj.hom ⁻¹ᵁ U).ι ≫ stj.hom = fZ ≫ U.ι := by
            have hcomm : qU ≫ (st0.hom ∣_ U) = stj.hom ∣_ U := by
              rw [← cancel_mono U.ι]; simp [qU, hq_hom]
            dsimp [fZ]
            rw [← morphismRestrict_ι]
            calc pullback.snd qU qU ≫ (stj.hom ∣_ U) ≫ U.ι
                = (pullback.snd qU qU ≫ qU) ≫ (st0.hom ∣_ U) ≫ U.ι := by
                  rw [← hcomm, Category.assoc, Category.assoc]
              _ = (pullback.fst qU qU ≫ qU) ≫ (st0.hom ∣_ U) ≫ U.ι := by
                  rw [pullback.condition]
              _ = (pullback.fst qU qU ≫ (stj.hom ∣_ U)) ≫ U.ι := by
                  rw [Category.assoc, ← Category.assoc qU, hcomm, Category.assoc]
          have hx' : (stj.hom ⁻¹ᵁ U).ι.base ((pullback.snd qU qU).base x.1) ∈ stj.hom ⁻¹ᵁ W := by
            change stj.hom.base ((stj.hom ⁻¹ᵁ U).ι.base ((pullback.snd qU qU).base x.1)) ∈ W
            have h1x := congr($(h1).base x.1)
            exact h1x.symm ▸ hx
          refine ⟨⟨((stj.hom ⁻¹ᵁ U).ι).base ((pullback.snd qU qU).base x.1), hx'⟩, ?_⟩
          apply (stj.hom ⁻¹ᵁ U).ι.injective
          change (ιjWU ≫ (stj.hom ⁻¹ᵁ U).ι).base _ = _
          rw [Scheme.homOfLE_ι]
          rfl)
      have hm₁ : m₁ ≫ ιjWU = (fZ ⁻¹ᵁ W').ι ≫ pullback.fst qU qU :=
        IsOpenImmersion.lift_fac _ _ _
      have hm₂ : m₂ ≫ ιjWU = (fZ ⁻¹ᵁ W').ι ≫ pullback.snd qU qU :=
        IsOpenImmersion.lift_fac _ _ _
      have hm_eq : m₁ ≫ qW = m₂ ≫ qW := by
        let ι0WU : (st0.hom ⁻¹ᵁ W).toScheme ⟶ (st0.hom ⁻¹ᵁ U).toScheme :=
          st0.W.toScheme.homOfLE (st0.hom.preimage_mono hWU)
        rw [← cancel_mono ι0WU, Category.assoc, Category.assoc]
        have hsq : qW ≫ ι0WU = ιjWU ≫ qU := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ U).ι]
          simp [qW, qU, ι0WU, ιjWU]
        rw [hsq, ← Category.assoc, ← Category.assoc, hm₁, hm₂, Category.assoc, Category.assoc,
          pullback.condition]
      dsimp [a₁, a₂]
      rw [← Category.assoc, ← hm₁, Category.assoc, hW_eq, ← Category.assoc, hm_eq,
        Category.assoc, ← hW_eq, ← Category.assoc, hm₂, Category.assoc]
    have hdisjW' : Disjoint (W' : Set U.toScheme) K := hKdisj W' hZ_eq
    exact Set.disjoint_left.mp hdisjW' hyW hy'K
  have hGuniv : G = Set.univ := by
    rcases isClopen_iff.mp (⟨hGclosed, hGopen⟩ : IsClopen G) with h | h
    · exfalso; rw [h] at hsG; exact hsG
    · exact h
  have hG_all : ∀ t : S, ∃ V : S.Opens, t ∈ V ∧ HasLocalDesc V := fun t ↦ by
    have : t ∈ G := hGuniv.symm ▸ Set.mem_univ t
    exact this
  classical
  choose Vt hVt_mem hVt_desc using hG_all
  choose gt hgt_hom hgt_fac using hVt_desc
  let 𝒰 : st0.W.toScheme.OpenCover := st0.W.toScheme.openCoverOfIsOpenCover
    (fun t : S ↦ st0.hom ⁻¹ᵁ Vt t)
    (.mk (by
      rw [eq_top_iff]
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨st0.hom.base x, hVt_mem (st0.hom.base x)⟩))
  let gt' : ∀ t : 𝒰.I₀, 𝒰.X t ⟶ X.left := fun t ↦ gt t
  have hglue_compat : ∀ t₁ t₂ : 𝒰.I₀,
      pullback.fst (𝒰.f t₁) (𝒰.f t₂) ≫ gt' t₁ = pullback.snd (𝒰.f t₁) (𝒰.f t₂) ≫ gt' t₂ := by
    intro (t₁ : S) (t₂ : S)
    let V12 : S.Opens := Vt t₁ ⊓ Vt t₂
    let ι1 : (st0.hom ⁻¹ᵁ V12).toScheme ⟶ (st0.hom ⁻¹ᵁ Vt t₁).toScheme :=
      st0.W.toScheme.homOfLE (st0.hom.preimage_mono inf_le_left)
    let ι2 : (st0.hom ⁻¹ᵁ V12).toScheme ⟶ (st0.hom ⁻¹ᵁ Vt t₂).toScheme :=
      st0.W.toScheme.homOfLE (st0.hom.preimage_mono inf_le_right)
    have hg12 : ι1 ≫ gt t₁ = ι2 ≫ gt t₂ := by
      refine hDesc_uniq V12 (ι1 ≫ gt t₁) (ι2 ≫ gt t₂) ?_ ?_ ?_ ?_
      · rw [Category.assoc, hgt_hom t₁, ← Category.assoc, Scheme.homOfLE_ι]
      · rw [Category.assoc, hgt_hom t₂, ← Category.assoc, Scheme.homOfLE_ι]
      · have hcomp : st0.limitProj.resLE (st0.hom ⁻¹ᵁ V12) (c.pt.hom ⁻¹ᵁ V12)
            (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ ι1 =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono inf_le_left) ≫
            st0.limitProj.resLE (st0.hom ⁻¹ᵁ Vt t₁) (c.pt.hom ⁻¹ᵁ Vt t₁)
              (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ Vt t₁).ι]; simp [ι1, V12]
        rw [← Category.assoc, hcomp, Category.assoc, hgt_fac t₁, ← Category.assoc,
          Scheme.homOfLE_ι]
      · have hcomp : st0.limitProj.resLE (st0.hom ⁻¹ᵁ V12) (c.pt.hom ⁻¹ᵁ V12)
            (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ ι2 =
            c.pt.left.homOfLE (c.pt.hom.preimage_mono inf_le_right) ≫
            st0.limitProj.resLE (st0.hom ⁻¹ᵁ Vt t₂) (c.pt.hom ⁻¹ᵁ Vt t₂)
              (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) := by
          rw [← cancel_mono (st0.hom ⁻¹ᵁ Vt t₂).ι]; simp [ι2, V12]
        rw [← Category.assoc, hcomp, Category.assoc, hgt_fac t₂, ← Category.assoc,
          Scheme.homOfLE_ι]
    let P := pullback (st0.hom ⁻¹ᵁ Vt t₁).ι (st0.hom ⁻¹ᵁ Vt t₂).ι
    let p1 : P ⟶ (st0.hom ⁻¹ᵁ Vt t₁).toScheme :=
      pullback.fst (st0.hom ⁻¹ᵁ Vt t₁).ι (st0.hom ⁻¹ᵁ Vt t₂).ι
    let p2 : P ⟶ (st0.hom ⁻¹ᵁ Vt t₂).toScheme :=
      pullback.snd (st0.hom ⁻¹ᵁ Vt t₁).ι (st0.hom ⁻¹ᵁ Vt t₂).ι
    change p1 ≫ gt t₁ = p2 ≫ gt t₂
    let m : P ⟶ (st0.hom ⁻¹ᵁ V12).toScheme :=
      IsOpenImmersion.lift (st0.hom ⁻¹ᵁ V12).ι (p1 ≫ (st0.hom ⁻¹ᵁ Vt t₁).ι) (by
        rintro z ⟨x, rfl⟩
        rw [Scheme.Opens.range_ι]
        have h1 : (p1 ≫ (st0.hom ⁻¹ᵁ Vt t₁).ι).base x ∈ st0.hom ⁻¹ᵁ Vt t₁ := (p1.base x).2
        have h2 : (p1 ≫ (st0.hom ⁻¹ᵁ Vt t₁).ι).base x ∈ st0.hom ⁻¹ᵁ Vt t₂ := by
          have hcond : p1 ≫ (st0.hom ⁻¹ᵁ Vt t₁).ι = p2 ≫ (st0.hom ⁻¹ᵁ Vt t₂).ι :=
            pullback.condition
          rw [hcond]
          exact (p2.base x).2
        exact ⟨h1, h2⟩)
    have hm1 : m ≫ ι1 = p1 := by
      refine (cancel_mono (st0.hom ⁻¹ᵁ Vt t₁).ι).mp ?_
      rw [Category.assoc, Scheme.homOfLE_ι]
      exact IsOpenImmersion.lift_fac _ _ _
    have hm2 : m ≫ ι2 = p2 := by
      refine (cancel_mono (st0.hom ⁻¹ᵁ Vt t₂).ι).mp ?_
      rw [Category.assoc, Scheme.homOfLE_ι]
      exact (IsOpenImmersion.lift_fac _ _ _).trans pullback.condition
    rw [← hm1, ← hm2, Category.assoc, Category.assoc, hg12]
  let gGlob : st0.W.toScheme ⟶ X.left := 𝒰.glueMorphisms gt' hglue_compat
  have hgGlob_hom : gGlob ≫ X.hom = st0.hom := by
    refine 𝒰.hom_ext _ _ fun t ↦ ?_
    dsimp only [gGlob]
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact hgt_hom t
  have hgGlob_fac : st0.limitProj ≫ gGlob = h.left := by
    let 𝒰c : c.pt.left.OpenCover := c.pt.left.openCoverOfIsOpenCover
      (fun t : S ↦ c.pt.hom ⁻¹ᵁ Vt t)
      (.mk (by
        rw [eq_top_iff]
        intro x _
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c.pt.hom.base x, hVt_mem (c.pt.hom.base x)⟩))
    refine 𝒰c.hom_ext _ _ fun t ↦ ?_
    let tS : S := t
    let tU : 𝒰.I₀ := tS
    have hres : 𝒰c.f t ≫ st0.limitProj =
        st0.limitProj.resLE (st0.hom ⁻¹ᵁ Vt tS) (c.pt.hom ⁻¹ᵁ Vt tS)
          (by rw [← Scheme.Hom.comp_preimage, st0.limitProj_hom]) ≫ 𝒰.f tU :=
      (Scheme.Hom.resLE_comp_ι st0.limitProj _).symm
    have hfac : 𝒰.f tU ≫ gGlob = gt tS := Scheme.Cover.ι_glueMorphisms 𝒰 gt' hglue_compat tU
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ gGlob) hres).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hfac).trans (hgt_fac tS))))
  let gFinal : D.obj st0.j₀ ⟶ X :=
    Over.homMk (st0.proj (𝟙 st0.j₀) ≫ gGlob) (by
      rw [Category.assoc, hgGlob_hom, st0.proj_hom])
  refine ⟨st0.j₀, gFinal, ?_⟩
  ext
  simp only [gFinal, Over.comp_left, Over.homMk_left, ← Category.assoc, st0.π_comp_proj, hgGlob_fac]

/-! ## Section 7: PreservesColimit and main theorem -/

private lemma preservesColimit_yoneda_of_connected (X : Over S) [IsFinite X.hom] [Etale X.hom] :
    PreservesColimit D.op (yoneda.obj X) where
  preserves {c hc} := by
    rw [Limits.Types.isColimit_iff_coconeTypesIsColimit]
    refine ⟨⟨?_, ?_⟩⟩
    · rw [Functor.CoconeTypes.descColimitType_injective_iff_of_isFiltered']
      intro k g₁ g₂ hg
      obtain ⟨k', u, hu⟩ := exists_hom_comp_eq_comp_global D X c.unop hc.unop g₁ g₂ hg
      exact ⟨.op k', u.op, hu⟩
    · intro g
      obtain ⟨k, u, hu⟩ := exists_π_app_comp_eq_global D X c.unop hc.unop g
      exact ⟨Functor.ιColimitType _ (.op k) u, hu⟩

end Surjectivity

theorem main_proof :
    ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
      {S : Scheme.{u}} [ConnectedSpace S]
      (D : Iᵒᵖ ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] [∀ i, Etale (D.obj i).hom]
      (X : Over S) [IsFinite X.hom] [Etale X.hom],
      HasLimit D ∧ PreservesColimit D.op (yoneda.obj X) := by
  intro I _ _ _ S _ D _ _ X _ _
  exact ⟨hasLimit_of_isAffineHom D, preservesColimit_yoneda_of_connected D X⟩

end Mo231796Proof

theorem OMA.solution : type_of% @OMA.S_mo_231796.main :=
  Mo231796Proof.main_proof
