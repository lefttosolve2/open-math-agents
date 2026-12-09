import OMAStatements.S_mo_290580

/-! Use the constant rational group scheme. Its components satisfy the geometric hypotheses, while the component group surjects onto the additive rationals. -/

set_option maxHeartbeats 4000000 in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory MonObj OMA.S_mo_290580 in
open scoped Function CategoryTheory.MonObj in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290580.main) := by
  intro h
  specialize h (ULift ℚ)
  let K := ULift ℚ
  have H : IsGlobalField K → _ := h
  let S := Spec (CommRingCat.of K)
  let A := Multiplicative K
  let L1 : A → Scheme.{_} := fun _ => S
  let X : Scheme.{_} := ∐ L1
  let inc (a : A) : S ⟶ X := Sigma.ι L1 a
  let f : X ⟶ S := Sigma.desc fun _ => 𝟙 S
  let P : Over S := Over.mk f

  have L2 (a : A) : inc a ≫ f = 𝟙 S := by
    simp [inc, f]

  have L3 : DiscreteTopology X :=
    (sigmaMk L1).symm.isEmbedding.discreteTopology

  let L4 : LocallyConstant X A :=
    let _ := L3
    ⟨fun x => ((sigmaMk L1).symm x).1, IsLocallyConstant.of_discrete _⟩

  have L5 (a : A) (x : S) : L4 (inc a x) = a := by
    change ((sigmaMk L1).symm (inc a x)).1 = a
    rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

  have L6 (a : A) (x : X) : x ∈ Set.range (inc a) ↔ L4 x = a := by
    constructor
    · rintro ⟨y, rfl⟩
      exact L5 a y
    · intro h
      obtain ⟨⟨b, y⟩, rfl⟩ := (sigmaMk L1).surjective x
      rw [sigmaMk_mk] at h ⊢
      rw [L5] at h
      exact ⟨y, by rw [h]⟩

  let L7 {T : Over S} (g : T ⟶ P) : LocallyConstant T.left A :=
    L4.comap g.left.base.hom

  let L8 {T : Over S} (c : LocallyConstant T.left A) (a : A) :
      T.left.Opens :=
    ⟨{x | c x = a}, c.isLocallyConstant.isOpen_fiber a⟩

  let L9 {T : Over S} (c : LocallyConstant T.left A) :
      IsColimit (Cofan.mk T.left (fun a => (L8 c a).ι)) := by
    apply (nonempty_isColimit_cofanMk_of (fun a => (L8 c a).ι) ?_ ?_).some
    · apply top_le_iff.mp
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c x, by simp [L8]⟩
    · intro a b hab
      simp only [Scheme.Opens.opensRange_ι]
      change Disjoint (L8 c a) (L8 c b)
      apply disjoint_iff.mpr
      ext x
      change (c x = a ∧ c x = b) ↔ False
      exact ⟨fun h => hab (h.1.symm.trans h.2), False.elim⟩

  let L10 {T : Over S} (c : LocallyConstant T.left A) : T ⟶ P := by
    let d : Cofan (fun a => (L8 c a).toScheme) :=
      Cofan.mk X (fun a => (L8 c a).ι ≫ T.hom ≫ inc a)
    refine Over.homMk ((L9 c).desc d) ?_
    apply (L9 c).hom_ext
    intro a
    rcases a with ⟨a⟩
    have ha : (L8 c a).ι ≫ (L9 c).desc d =
        (L8 c a).ι ≫ T.hom ≫ inc a := (L9 c).fac d ⟨a⟩
    change (L8 c a).ι ≫ (L9 c).desc d ≫ f = (L8 c a).ι ≫ T.hom
    rw [← Category.assoc, ha]
    simp only [Category.assoc, L2, Category.comp_id]

  have L11 {T : Over S} : Function.Surjective (L7 (T := T)) := by
    intro c
    refine ⟨L10 c, ?_⟩
    apply LocallyConstant.ext
    intro x
    let y : (L8 c (c x)).toScheme := ⟨x, rfl⟩
    change L4 ((L10 c).left ((L8 c (c x)).ι y)) = c x
    have h := (L9 c).fac
      (Cofan.mk X (fun a => (L8 c a).ι ≫ T.hom ≫ inc a)) (Discrete.mk (c x))
    change (L8 c (c x)).ι ≫ (L10 c).left = (L8 c (c x)).ι ≫ T.hom ≫ inc (c x) at h
    have he := congrArg (fun g : (L8 c (c x)).toScheme ⟶ X => g y) h
    simpa only [Scheme.Hom.comp_apply, L5] using congrArg (fun z : X => L4 z) he |>.trans
      (L5 (c x) (T.hom ((L8 c (c x)).ι y)))

  have L12 {T : Over S} : Function.Injective (L7 (T := T)) := by
    intro g h e
    apply Over.OverMorphism.ext
    apply (L9 (L7 g)).hom_ext
    intro a
    rcases a with ⟨a⟩
    change (L8 (L7 g) a).ι ≫ g.left = (L8 (L7 g) a).ι ≫ h.left
    let U := L8 (L7 g) a
    have fac (s : T ⟶ P) (hs : L7 s = L7 g) :
        U.ι ≫ s.left = U.ι ≫ T.hom ≫ inc a := by
      have hr : Set.range (U.ι ≫ s.left) ⊆ Set.range (inc a) := by
        rintro _ ⟨x, rfl⟩
        rw [L6, Scheme.Hom.comp_apply]
        change L7 s (U.ι x) = a
        rw [hs]
        exact x.2
      let l := IsOpenImmersion.lift (inc a) (U.ι ≫ s.left) hr
      have hl : l ≫ inc a = U.ι ≫ s.left := IsOpenImmersion.lift_fac _ _ _
      have hlf : l = U.ι ≫ T.hom := calc
        l = (l ≫ inc a) ≫ f := by rw [Category.assoc, L2, Category.comp_id]
        _ = U.ι ≫ T.hom := by
          have sw : s.left ≫ f = T.hom := s.w
          rw [hl, Category.assoc, sw]
      rw [← hl, hlf, Category.assoc]
    exact (fac g rfl).trans (fac h e.symm).symm

  let L13 : (Over S)ᵒᵖ ⥤ CommGrpCat.{_} := {
    obj T := CommGrpCat.of (LocallyConstant T.unop.left A)
    map g := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom g.unop.left.base.hom)
    map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => LocallyConstant.ext fun _ => rfl)
    map_comp _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => LocallyConstant.ext fun _ => rfl) }

  let L14 : (L13 ⋙ forget CommGrpCat).RepresentableBy P := {
    homEquiv := Equiv.ofBijective L7 ⟨L12, L11⟩
    homEquiv_comp g h := by
      change L7 (g ≫ h) = (L7 h).comap g.left.base.hom
      ext x
      rfl }

  let L15 : CommGrpObj P :=
    CommGrpObj.ofRepresentableBy P L13 L14

  have L16 {W : MorphismProperty Scheme.{_}} [IsZariskiLocalAtSource W]
      (h : W (𝟙 S)) : W f := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := W) (sigmaOpenCover L1)).mpr
    intro a
    let b : A := a
    exact (L2 b).symm ▸ h

  have L17 {W : MorphismProperty Scheme.{_}} {Q}
      [HasRingHomProperty W Q] (h : W (𝟙 S)) : W f := by
    let 𝒰 := sigmaOpenCover L1
    have (a : 𝒰.I₀) : IsAffine (𝒰.X a) := inferInstanceAs (IsAffine S)
    apply HasRingHomProperty.of_source_openCover (P := W) 𝒰
    intro a
    apply HasRingHomProperty.appTop W
    let b : A := a
    exact (L2 b).symm ▸ h

  have L18 : Smooth f :=
    L17 (W := @Smooth.{_}) (inferInstanceAs (Smooth (𝟙 S)))

  have L19 : LocallyOfFiniteType f :=
    L17 (W := @LocallyOfFiniteType.{_}) (inferInstanceAs (LocallyOfFiniteType (𝟙 S)))

  have L20 : IsLocalIso f := by
    apply L16 (W := @IsLocalIso.{_})
    constructor
    intro x
    refine ⟨⊤, trivial, ?_⟩
    rw [Category.comp_id]
    infer_instance

  have L21 {Y Z : Scheme.{_}} (g : Y ⟶ Z)
      [DiscreteTopology Z] [IsLocalIso g] : DiscreteTopology Y := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    obtain ⟨U, hx, hU⟩ := IsLocalIso.exists_isOpenImmersion (f := g) x
    let _ := hU
    let z : U.toScheme := ⟨x, hx⟩
    have he : (U.ι ≫ g) ⁻¹' ({(U.ι ≫ g) z} : Set Z) = ({z} : Set U.toScheme) := by
      ext w
      change (U.ι ≫ g) w = (U.ι ≫ g) z ↔ w = z
      exact ⟨fun h => (U.ι ≫ g).isOpenEmbedding.injective h, congrArg (U.ι ≫ g)⟩
    have ho : IsOpen ({z} : Set U.toScheme) := by
      rw [← he]
      exact (U.ι ≫ g).continuous.isOpen_preimage _ (isOpen_discrete _)
    simpa [z] using U.ι.isOpenEmbedding.isOpenMap _ ho

  have L22 : IsSeparated f := by
    let _ := L3
    have : IsLocalIso (pullback.fst f f) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsLocalIso.{_})
        (IsPullback.of_hasPullback f f).flip L20
    let _ := L21 (pullback.fst f f)
    exact ⟨IsClosedImmersion.of_isPreimmersion _ (isClosed_discrete _)⟩

  let L23 (a : A) : X.Opens := (inc a).opensRange

  have L24 (a : A) : IsIso ((L23 a).ι ≫ f) := by
    have h : Set.range (L23 a).ι = Set.range (inc a) := by simp [L23]
    let e := IsOpenImmersion.isoOfRangeEq (L23 a).ι (inc a) h
    have he : e.hom ≫ inc a = (L23 a).ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have he' : (L23 a).ι ≫ f = e.hom := by rw [← he, Category.assoc, L2, Category.comp_id]
    rw [he']
    infer_instance

  have L25 {Y : Scheme.{_}} (g : Y ⟶ S) [IsIso g] :
      HasProjectiveEmbedding g := by
    exact ⟨0, Over.homMk g (Category.comp_id g), inferInstanceAs (IsClosedImmersion g)⟩

  have L26 : HasStratification P := by
    refine ⟨A, Countable.of_equiv ℚ (Multiplicative.ofAdd.trans Equiv.ulift.symm), L23, ?_, ?_, ?_⟩
    · apply top_le_iff.mp
      intro x _
      obtain ⟨⟨a, y⟩, rfl⟩ := (sigmaMk L1).surjective x
      rw [sigmaMk_mk]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨y, rfl⟩⟩
    · exact fun _ _ hab => disjoint_opensRange_sigmaι _ _ _ hab
    · intro a
      have : IsIso ((L23 a).ι ≫ f) := L24 a
      refine ⟨inferInstanceAs (LocallyOfFiniteType ((L23 a).ι ≫ f)),
        inferInstanceAs (QuasiCompact ((L23 a).ι ≫ f)), fun _ => ⊤, monotone_const,
        by simp, ?_⟩
      intro n
      let g := (⊤ : (L23 a).toScheme.Opens).ι ≫ (L23 a).ι ≫ f
      have : IsIso g :=
        inferInstanceAs (IsIso (((L23 a).toScheme.topIso).hom ≫ (L23 a).ι ≫ f))
      obtain ⟨n, i, hi⟩ := L25 g
      let _ := hi
      exact ⟨n, i, inferInstance⟩

  let L27 : NumberField K := {
    to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    to_finiteDimensional := inferInstance }

  have L28 : ¬ AddGroup.FG ℚ := by
    classical
    intro hf
    obtain ⟨s, hs, hfin⟩ := AddGroup.fg_iff.mp hf
    
    let d := ∏ q ∈ hfin.toFinset, Rat.den q
    have hd : 0 < d := Finset.prod_pos fun q _ => q.den_pos
    let B : AddSubgroup ℚ :=
      { carrier := {q | q.den ∣ d}
        zero_mem' := by simp
        add_mem' := fun {q r} hq hr => (Rat.add_den_dvd_lcm q r).trans (Nat.lcm_dvd hq hr)
        neg_mem' := fun {q} hq => by simpa only [Set.mem_ofPred_eq, Rat.den_neg_eq_den] using hq }
    have hb : AddSubgroup.closure s ≤ B := (AddSubgroup.closure_le B).mpr fun q hq =>
      Finset.dvd_prod_of_mem Rat.den (hfin.mem_toFinset.mpr hq)
    rw [hs] at hb
    have hq : ((d + 1 : ℕ) : ℚ)⁻¹.den ∣ d := hb (AddSubgroup.mem_top _)
    simp only [Rat.den_inv, Rat.num_natCast, Int.natAbs_natCast] at hq
    exact (Nat.not_succ_le_self d) (Nat.le_of_dvd hd hq)

  let _ : CommGrpObj P := L15

  let L29 (T : Over S) (x : T.left) : (T ⟶ P) →* A :=
    (LocallyConstant.evalMonoidHom x).comp
      ((yonedaGrpObjIsoOfRepresentableBy P
        (L13 ⋙ forget₂ CommGrpCat GrpCat) L14).hom.app (op T)).hom

  have L30 : identityPoint P ∈ L23 1 := by
    change (MonObj.one (X := P)).left (IsLocalRing.closedPoint K) ∈ Set.range (inc 1)
    rw [L6]
    exact (L29 (𝟙_ (Over S)) (IsLocalRing.closedPoint K)).map_one

  have L31 :
      (L23 1 : Set X) = connectedComponent (identityPoint P) := by
    have : DiscreteTopology (↥P.left) := L3
    rw [connectedComponent_eq_singleton]
    ext x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h
      obtain ⟨z, hz⟩ := L30
      exact (hy.symm.trans ((congrArg (inc 1) (Subsingleton.elim y z)).trans hz))
    · rintro (rfl : x = identityPoint P)
      exact L30

  have L32 : ¬ Group.FG (geometricComponentGroup P (L23 1)) := by
    intro h
    let T := geometricBase K
    let x : T.left := IsLocalRing.closedPoint (AlgebraicClosure K)
    let φ := L29 T x
    have hsurj : Function.Surjective φ := by
      intro a
      refine ⟨Over.homMk (T.hom ≫ inc a) (by
        change (T.hom ≫ inc a) ≫ f = T.hom
        rw [Category.assoc, L2, Category.comp_id]), ?_⟩
      change L4 ((T.hom ≫ inc a) x) = a
      rw [Scheme.Hom.comp_apply, L5]
    have hker : Subgroup.closure {g : GeometricPoints P | g.left x ∈ L23 1} ≤ φ.ker := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      change L4 (g.left x) = 1
      exact (L6 1 _).mp hg
    have : Group.FG (A) :=
      Group.fg_of_surjective (QuotientGroup.lift_surjective_of_surjective _ φ hsurj hker)
    let e : A ≃* Multiplicative ℚ := MulEquiv.ulift
    exact L28 (AddGroup.fg_iff_mul_fg.mpr
      (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective))

  have L33 (a : A) :
      LocallyOfFiniteType ((L23 a).ι ≫ f) ∧ QuasiCompact ((L23 a).ι ≫ f) ∧
        HasProjectiveEmbedding ((L23 a).ι ≫ f) := by
    have := L24 a
    exact ⟨inferInstance, inferInstance, L25 _⟩

  apply L32
  refine H (Or.inl L27) P L18 L22 L19
    L26 (L23 1) L31
    (L33 1).1 (L33 1).2.1 (L33 1).2.2
