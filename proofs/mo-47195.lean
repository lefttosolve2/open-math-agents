import OMAStatements.S_mo_47195

/-!
The fraction field is the filtered colimit of the localizations at
single nonzero elements. On spectra, this gives a limit of principal
opens, and the limit is preserved by pulling back to the source scheme.
The finite-presentation factorization theorem supplies a morphism
at one stage, which the pullback property lifts to the target over
that same principal open.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_47195

/-- A map to the original target over the base determines the map to its base change. -/
lemma descend_to_base_change {X Y S U G : Scheme}
    (x : X ⟶ S) (y : Y ⟶ S) (u : U ⟶ S) (v : G ⟶ S)
    (i : G ⟶ U) (hi : i ≫ u = v)
    (f : pullback x v ⟶ pullback y v)
    (hf : f ≫ pullback.snd y v = pullback.snd x v)
    (g₀ : pullback x u ⟶ Y)
    (hg₀ : g₀ ≫ y = pullback.snd x u ≫ u)
    (hfg : pullback.lift (pullback.fst x v) (pullback.snd x v ≫ i)
      (by simp [Category.assoc, hi, pullback.condition]) ≫ g₀ =
        f ≫ pullback.fst y v) :
    ∃ (iX : pullback x v ⟶ pullback x u)
      (iY : pullback y v ⟶ pullback y u)
      (g : pullback x u ⟶ pullback y u),
      iX ≫ pullback.fst x u = pullback.fst x v ∧
      iX ≫ pullback.snd x u = pullback.snd x v ≫ i ∧
      iY ≫ pullback.fst y u = pullback.fst y v ∧
      iY ≫ pullback.snd y u = pullback.snd y v ≫ i ∧
      g ≫ pullback.snd y u = pullback.snd x u ∧
      iX ≫ g = f ≫ iY := by
  let iX : pullback x v ⟶ pullback x u := pullback.lift (pullback.fst x v) (pullback.snd x v ≫ i)
    (by simp [Category.assoc, hi, pullback.condition])
  let iY : pullback y v ⟶ pullback y u := pullback.lift (pullback.fst y v) (pullback.snd y v ≫ i)
    (by simp [Category.assoc, hi, pullback.condition])
  let g : pullback x u ⟶ pullback y u := pullback.lift g₀ (pullback.snd x u) hg₀
  refine ⟨iX, iY, g, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _, ?_⟩
  apply pullback.hom_ext
  · simpa only [Category.assoc, g, pullback.lift_fst, iY, iX] using hfg
  · simp only [Category.assoc, g, pullback.lift_snd, iY, iX, reassoc_of% hf]

end OMA.S_mo_47195

namespace OMA.S_mo_47195

private structure Denominator (R : Type) [CommRing R] where
  value : R
  nonzero : value ≠ 0

variable {R : Type} [CommRing R] [IsDomain R]

private instance : Preorder (Denominator R) where
  le a b := a.value ∣ b.value
  le_refl a := dvd_refl a.value
  le_trans _ _ _ := dvd_trans

private def unitDenominator : Denominator R := ⟨1, one_ne_zero⟩

private instance : Nonempty (Denominator R) := ⟨unitDenominator⟩

private instance : IsDirectedOrder (Denominator R) where
  directed a b := ⟨⟨a.value * b.value, mul_ne_zero a.nonzero b.nonzero⟩,
    dvd_mul_right _ _, dvd_mul_left _ _⟩

private noncomputable def awayMap {a b : Denominator R} (f : a ⟶ b) :
    Localization.Away a.value →+* Localization.Away b.value :=
  IsLocalization.Away.lift a.value
    (IsLocalization.Away.isUnit_of_dvd b.value (leOfHom f))

omit [IsDomain R] in
private theorem awayMap_algebraMap {a b : Denominator R} (f : a ⟶ b) (r : R) :
    awayMap f (algebraMap R (Localization.Away a.value) r) =
      algebraMap R (Localization.Away b.value) r :=
  IsLocalization.Away.lift_eq _ _ _

private noncomputable def awayDiagram : Denominator R ⥤ CommRingCat where
  obj a := CommRingCat.of (Localization.Away a.value)
  map f := CommRingCat.ofHom (awayMap f)
  map_id a := by
    apply CommRingCat.hom_ext
    change awayMap (𝟙 a) = RingHom.id _
    apply IsLocalization.ringHom_ext (Submonoid.powers a.value)
    exact RingHom.ext (awayMap_algebraMap (𝟙 a))
  map_comp {a b c} f g := by
    apply CommRingCat.hom_ext
    change awayMap (f ≫ g) = (awayMap g).comp (awayMap f)
    apply IsLocalization.ringHom_ext (Submonoid.powers a.value)
    ext r
    simp only [RingHom.comp_apply, awayMap_algebraMap]

private noncomputable def awayToFraction (a : Denominator R) :
    Localization.Away a.value →+* FractionRing R :=
  IsLocalization.Away.lift a.value
    (isUnit_iff_ne_zero.2 (by
      simpa only [map_zero] using
        (IsFractionRing.injective R (FractionRing R)).ne a.nonzero))

private noncomputable def awayCocone : Cocone (awayDiagram (R := R)) where
  pt := CommRingCat.of (FractionRing R)
  ι.app a := CommRingCat.ofHom (awayToFraction a)
  ι.naturality {a b} f := by
    apply CommRingCat.hom_ext
    change (awayToFraction b).comp (awayMap f) = (awayToFraction a).comp (RingHom.id _)
    apply IsLocalization.ringHom_ext (Submonoid.powers a.value)
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, awayMap_algebraMap, awayToFraction,
      IsLocalization.Away.lift_eq]


private noncomputable def awayBaseMap (s : Cocone (awayDiagram (R := R))) : R →+* s.pt :=
  (s.ι.app unitDenominator).hom.comp (algebraMap R (Localization.Away (unitDenominator (R := R)).value))

private theorem awayBaseMap_eq (s : Cocone (awayDiagram (R := R))) (a : Denominator R) (r : R) :
    s.ι.app a (algebraMap R (Localization.Away a.value) r) = awayBaseMap s r := by
  let f : unitDenominator ⟶ a := homOfLE (one_dvd a.value)
  have h := congr($(s.ι.naturality f).hom (algebraMap R (Localization.Away (unitDenominator (R := R)).value) r))
  change s.ι.app a (awayMap f (algebraMap R (Localization.Away (unitDenominator (R := R)).value) r)) =
    awayBaseMap s r at h
  rwa [awayMap_algebraMap] at h

private theorem awayBaseMap_isUnit (s : Cocone (awayDiagram (R := R))) (r : nonZeroDivisors R) :
    IsUnit (awayBaseMap s r) := by
  let a : Denominator R := ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.property⟩
  rw [← awayBaseMap_eq s a (r : R)]
  exact (IsLocalization.Away.algebraMap_isUnit a.value
    (S := Localization.Away a.value)).map (s.ι.app a).hom

private noncomputable def awayCocone_isColimit : IsColimit (awayCocone (R := R)) where
  desc s := CommRingCat.ofHom
    (IsLocalization.lift (S := FractionRing R) (awayBaseMap_isUnit s))
  fac s a := by
    apply CommRingCat.hom_ext
    change (IsLocalization.lift (S := FractionRing R) (awayBaseMap_isUnit s)).comp
      (awayToFraction a) = (s.ι.app a).hom
    apply IsLocalization.ringHom_ext (Submonoid.powers a.value)
    ext r
    simp only [RingHom.comp_apply, awayToFraction, IsLocalization.Away.lift_eq,
      IsLocalization.lift_eq]
    exact (awayBaseMap_eq s a r).symm
  uniq s m hm := by
    apply CommRingCat.hom_ext
    change m.hom = IsLocalization.lift (S := FractionRing R) (awayBaseMap_isUnit s)
    apply IsLocalization.ringHom_ext (S := FractionRing R) (nonZeroDivisors R)
    ext r
    have h := congr($(hm unitDenominator).hom (algebraMap R (Localization.Away (unitDenominator (R := R)).value) r))
    change m.hom (awayToFraction unitDenominator (algebraMap R (Localization.Away (unitDenominator (R := R)).value) r)) =
      awayBaseMap s r at h
    change m.hom (algebraMap R (FractionRing R) r) =
      IsLocalization.lift (S := FractionRing R) (awayBaseMap_isUnit s)
        (algebraMap R (FractionRing R) r)
    rw [IsLocalization.lift_eq]
    simpa only [awayToFraction, IsLocalization.Away.lift_eq] using h

private noncomputable abbrev stageScheme (a : Denominator R) : Scheme := Spec (.of (Localization.Away a.value))

private noncomputable abbrev baseScheme : Scheme := Spec (.of R)

private noncomputable abbrev fractionScheme : Scheme := Spec (.of (FractionRing R))

private noncomputable def stageToBase (a : Denominator R) : stageScheme a ⟶ baseScheme (R := R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.value)))

private noncomputable def fractionToBase : fractionScheme (R := R) ⟶ baseScheme (R := R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

private noncomputable def fractionToStage (a : Denominator R) : fractionScheme (R := R) ⟶ stageScheme a :=
  Spec.map (CommRingCat.ofHom (awayToFraction a))

private noncomputable abbrev schemeDiagram : (Denominator R)ᵒᵖ ⥤ Scheme := awayDiagram.op ⋙ Scheme.Spec

private noncomputable abbrev schemeCone : Cone (schemeDiagram (R := R)) :=
  Scheme.Spec.mapCone (awayCocone (R := R)).op

private theorem awayToFraction_comp (a : Denominator R) :
    (awayToFraction a).comp (algebraMap R (Localization.Away a.value)) =
      algebraMap R (FractionRing R) :=
  IsLocalization.Away.lift_comp _ _

private theorem fractionToStage_comp (a : Denominator R) :
    fractionToStage a ≫ stageToBase a = fractionToBase := by
  unfold fractionToStage stageToBase fractionToBase
  rw [← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (awayToFraction_comp a)

private noncomputable def diagramToBase :
    schemeDiagram (R := R) ⟶ (Functor.const _).obj (baseScheme (R := R)) where
  app a := stageToBase a.unop
  naturality {a b} f := by
    change Spec.map (CommRingCat.ofHom (awayMap f.unop)) ≫ stageToBase b.unop =
      stageToBase a.unop ≫ 𝟙 _
    rw [Category.comp_id]
    unfold stageToBase
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((awayMap f.unop).comp
      (algebraMap R (Localization.Away b.unop.value)))) = _
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext (awayMap_algebraMap f.unop))

private noncomputable abbrev overBaseCone : Cone (Over.lift (schemeDiagram (R := R)) diagramToBase) :=
  Over.liftCone schemeDiagram diagramToBase schemeCone fractionToBase
    (fun a => fractionToStage_comp a.unop)

private noncomputable def overBaseConeLimit : IsLimit (overBaseCone (R := R)) :=
  Over.isLimitLiftCone (schemeDiagram (R := R)) diagramToBase schemeCone fractionToBase
    (fun a => fractionToStage_comp a.unop)
    (isLimitOfPreserves Scheme.Spec (awayCocone_isColimit (R := R)).op)

private noncomputable abbrev baseChangeFunctor {X : Scheme} (x : X ⟶ baseScheme (R := R)) :
    Over (baseScheme (R := R)) ⥤ Scheme :=
  Over.pullback x ⋙ Over.forget X

private noncomputable abbrev spreadDiagram {X : Scheme} (x : X ⟶ baseScheme (R := R)) :
    (Denominator R)ᵒᵖ ⥤ Scheme :=
  Over.lift schemeDiagram diagramToBase ⋙ baseChangeFunctor x

private noncomputable abbrev spreadCone {X : Scheme} (x : X ⟶ baseScheme (R := R)) :
    Cone (spreadDiagram x) :=
  (baseChangeFunctor x).mapCone overBaseCone

private noncomputable def spreadConeLimit {X : Scheme} (x : X ⟶ baseScheme (R := R)) :
    IsLimit (spreadCone x) := by
  let : (Over.pullback x).IsRightAdjoint := (Over.mapPullbackAdj x).isRightAdjoint
  let : IsConnected (Denominator R)ᵒᵖ := IsCofiltered.isConnected _
  let : PreservesLimit (Over.lift (schemeDiagram (R := R)) diagramToBase) (baseChangeFunctor x) := by
    change PreservesLimit _ (Over.pullback x ⋙ Over.forget X)
    infer_instance
  exact isLimitOfPreserves (baseChangeFunctor x) overBaseConeLimit

omit [IsDomain R] in
private theorem spreadMap_snd {X : Scheme} (x : X ⟶ baseScheme (R := R))
    {i j : (Denominator R)ᵒᵖ} (m : i ⟶ j) :
    (spreadDiagram x).map m ≫ pullback.snd (stageToBase j.unop) x =
      pullback.snd (stageToBase i.unop) x := by
  exact pullback.lift_snd _ _ _

omit [IsDomain R] in
private theorem spreadMap_fst {X : Scheme} (x : X ⟶ baseScheme (R := R))
    {i j : (Denominator R)ᵒᵖ} (m : i ⟶ j) :
    (spreadDiagram x).map m ≫ pullback.fst (stageToBase j.unop) x =
      pullback.fst (stageToBase i.unop) x ≫ schemeDiagram.map m := by
  exact pullback.lift_fst _ _ _

omit [IsDomain R] in
private theorem spreadMap_affine {X : Scheme} (x : X ⟶ baseScheme (R := R))
    {i j : (Denominator R)ᵒᵖ} (m : i ⟶ j) :
    IsAffineHom ((spreadDiagram x).map m) := by
  have hBase : schemeDiagram.map m ≫ stageToBase j.unop = stageToBase i.unop := by
    have h := diagramToBase.naturality m
    exact h.trans (Category.comp_id _)
  have hOuter : IsPullback ((spreadDiagram x).map m ≫ pullback.snd (stageToBase j.unop) x)
      (pullback.fst (stageToBase i.unop) x) x (schemeDiagram.map m ≫ stageToBase j.unop) := by
    erw [spreadMap_snd, hBase]
    exact (IsPullback.of_hasPullback (stageToBase i.unop) x).flip
  have h := hOuter.of_right (spreadMap_fst x m)
    (IsPullback.of_hasPullback (stageToBase j.unop) x).flip
  apply MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip
  change IsAffineHom (Spec.map (CommRingCat.ofHom (awayMap m.unop)))
  infer_instance

private theorem spreadCone_snd {X : Scheme} (x : X ⟶ baseScheme (R := R))
    (a : (Denominator R)ᵒᵖ) :
    (spreadCone x).π.app a ≫ pullback.snd (stageToBase a.unop) x =
      pullback.snd (fractionToBase (R := R)) x := by
  exact pullback.lift_snd _ _ _

private theorem spreadCone_fst {X : Scheme} (x : X ⟶ baseScheme (R := R))
    (a : (Denominator R)ᵒᵖ) :
    (spreadCone x).π.app a ≫ pullback.fst (stageToBase a.unop) x =
      pullback.fst (fractionToBase (R := R)) x ≫ fractionToStage a.unop := by
  exact pullback.lift_fst _ _ _

omit [IsDomain R] in
private noncomputable def spreadToBase {X : Scheme} (x : X ⟶ baseScheme (R := R)) :
    spreadDiagram x ⟶ (Functor.const _).obj (baseScheme (R := R)) where
  app a := pullback.snd (stageToBase a.unop) x ≫ x
  naturality {a b} m := by
    change _ ≫ pullback.snd (stageToBase b.unop) x ≫ x =
      (pullback.snd (stageToBase a.unop) x ≫ x) ≫ 𝟙 _
    rw [Category.comp_id]
    exact congrArg (fun k => k ≫ x) (spreadMap_snd x m)

end OMA.S_mo_47195

open OMA.S_mo_47195

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_47195.main := by
  intro R _ _ _ X Y x y _ hxCompact hxSeparated hyPresentation _ _ K v f hf
  change X ⟶ baseScheme (R := R) at x
  change Y ⟶ baseScheme (R := R) at y

  -- The diagram of principal opens of the base lifts to the source scheme.
  let : ∀ (i j : (Denominator R)ᵒᵖ) (m : i ⟶ j), IsAffineHom ((spreadDiagram x).map m) :=
    fun _ _ => spreadMap_affine x
  let : ∀ i : (Denominator R)ᵒᵖ, CompactSpace ((spreadDiagram x).obj i) := by
    intro i
    change CompactSpace ↥(pullback (stageToBase i.unop) x)
    have : CompactSpace ↥(stageScheme i.unop) :=
      inferInstanceAs (CompactSpace ↥(Spec (CommRingCat.of (Localization.Away i.unop.value))))
    infer_instance
  let : ∀ i : (Denominator R)ᵒᵖ, QuasiSeparatedSpace ((spreadDiagram x).obj i) := by
    intro i
    change QuasiSeparatedSpace ↥(pullback (stageToBase i.unop) x)
    have : QuasiSeparatedSpace ↥(stageScheme i.unop) :=
      inferInstanceAs (QuasiSeparatedSpace ↥(Spec (CommRingCat.of (Localization.Away i.unop.value))))
    have : QuasiSeparated (pullback.fst (stageToBase i.unop) x) :=
      inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (stageToBase i.unop) x)

  -- The morphism into Y factors through a stage because Y is locally of finite presentation.
  have hfBase : (f ≫ pullback.fst y v) ≫ y = pullback.snd x v ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf]
  let f₀ : pullback v x ⟶ Y :=
    (pullbackSymmetry v x).hom ≫ (f ≫ pullback.fst y v)
  have hf₀ : f₀ ≫ y = pullback.snd v x ≫ x := by
    dsimp only [f₀]
    rw [Category.assoc, hfBase, pullbackSymmetry_hom_comp_snd_assoc]
    exact pullback.condition
  have hOver : (spreadCone x).π ≫ spreadToBase x = (Functor.const _).map (f₀ ≫ y) := by
    ext a
    let q : pullback v x ⟶ pullback (stageToBase a.unop) x := (spreadCone x).π.app a
    have hq : q ≫ pullback.snd (stageToBase a.unop) x = pullback.snd v x := spreadCone_snd x a
    change q ≫ pullback.snd (stageToBase a.unop) x ≫ x = f₀ ≫ y
    rw [← Category.assoc, hq, hf₀]
  obtain ⟨a, g, hg, hgOver⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (spreadDiagram x) (spreadToBase x) y (spreadCone x) (spreadConeLimit x) f₀ hOver

  -- Recover the conventional order of the two factors of each pullback.
  let u := stageToBase a.unop
  let i := fractionToStage a.unop
  have hi : i ≫ u = v := fractionToStage_comp a.unop
  change pullback u x ⟶ Y at g
  let q : pullback v x ⟶ pullback u x := (spreadCone x).π.app a
  have hqg : q ≫ g = f₀ := hg
  have hqFst : q ≫ pullback.fst u x = pullback.fst v x ≫ i := spreadCone_fst x a
  have hqSnd : q ≫ pullback.snd u x = pullback.snd v x := spreadCone_snd x a
  let g₀ : pullback x u ⟶ Y := (pullbackSymmetry u x).inv ≫ g
  have hBase : g₀ ≫ y = pullback.snd x u ≫ u := by
    change g ≫ y = pullback.snd u x ≫ x at hgOver
    unfold g₀
    rw [Category.assoc, hgOver, pullbackSymmetry_inv_comp_snd_assoc]
    exact pullback.condition
  let mapX : pullback x v ⟶ pullback x u :=
    pullback.lift (pullback.fst x v) (pullback.snd x v ≫ i)
      (by simp [Category.assoc, hi, pullback.condition])
  have hMap : mapX ≫ (pullbackSymmetry u x).inv =
      (pullbackSymmetry v x).inv ≫ q := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst, hqFst,
        pullbackSymmetry_inv_comp_fst_assoc]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_snd, hqSnd,
        pullbackSymmetry_inv_comp_snd]
      exact pullback.lift_fst _ _ _
  have hCommutes : mapX ≫ g₀ = f ≫ pullback.fst y v := by
    rw [show mapX ≫ g₀ = (mapX ≫ (pullbackSymmetry u x).inv) ≫ g from
      (Category.assoc _ _ _).symm, hMap, Category.assoc, hqg]
    simp only [f₀, Iso.inv_hom_id_assoc]
  exact ⟨a.unop.value, a.unop.nonzero, awayToFraction a.unop, awayToFraction_comp a.unop,
    descend_to_base_change x y u v i hi f hf g₀ hBase hCommutes⟩
