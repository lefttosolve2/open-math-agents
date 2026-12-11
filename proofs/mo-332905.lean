import OMAStatements.S_mo_332905

namespace OMA.P_mo_332905

open CategoryTheory CategoryTheory.Limits

/-! ### Part 1: Exact Barr–Beck Comonadicity Criterion for `colim` -/

private lemma reflectsIso_of_comonadic {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [ComonadicLeftAdjoint F] : F.ReflectsIsomorphisms := by
  have _ : (Comonad.comparison (comonadicAdjunction F)).ReflectsIsomorphisms := inferInstance
  have _ : (Comonad.forget (comonadicAdjunction F).toComonad).ReflectsIsomorphisms := inferInstance
  let e : Comonad.comparison (comonadicAdjunction F) ⋙
      (comonadicAdjunction F).toComonad.forget ≅ F :=
    Comonad.comparisonForget (comonadicAdjunction F)
  constructor
  intro X Y f hf
  have hf' : IsIso ((Comonad.comparison (comonadicAdjunction F) ⋙
      (comonadicAdjunction F).toComonad.forget).map f) := by
    have hnat : (Comonad.comparison (comonadicAdjunction F) ⋙
        (comonadicAdjunction F).toComonad.forget).map f =
        e.hom.app X ≫ F.map f ≫ e.inv.app Y := by
      rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [hnat]
    infer_instance
  have h1 : IsIso ((Comonad.comparison (comonadicAdjunction F)).map f) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ (Comonad.forget (comonadicAdjunction F).toComonad) hf' _
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (Comonad.comparison (comonadicAdjunction F)) h1 _

private theorem part1 (J : Type) [SmallCategory J] (C : Type 1) [Category.{0} C]
    [HasColimitsOfShape J C] [HasEqualizers C] :
    Nonempty (ComonadicLeftAdjoint (colim : (J ⥤ C) ⥤ C)) ↔
      (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms ∧
      ∀ ⦃A B : J ⥤ C⦄ (f g : A ⟶ B),
        (colim : (J ⥤ C) ⥤ C).IsCosplitPair f g →
          PreservesLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C) := by
  constructor
  · rintro ⟨hcom⟩
    let _ : ComonadicLeftAdjoint (colim : (J ⥤ C) ⥤ C) := hcom
    refine ⟨reflectsIso_of_comonadic (colim : (J ⥤ C) ⥤ C), ?_⟩
    intro A B f g hcosplit
    have _ : (colim : (J ⥤ C) ⥤ C).IsCosplitPair f g := hcosplit
    let _ : CreatesLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C) :=
      Comonad.createsFSplitEqualizersOfComonadic (F := (colim : (J ⥤ C) ⥤ C)) f g
    exact preservesLimit_of_createsLimit_and_hasLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C)
  · rintro ⟨hrefl, hpres⟩
    have _ : (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms := hrefl
    have _ : Comonad.HasEqualizerOfIsCosplitPair (colim : (J ⥤ C) ⥤ C) :=
      ⟨fun _ _ _ => inferInstance⟩
    let _ : Comonad.PreservesLimitOfIsCosplitPair (colim : (J ⥤ C) ⥤ C) :=
      ⟨fun f g h => hpres f g h⟩
    exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
      (colimConstAdj (J := J) (C := C))⟩

/-! ### Part 2: Coreflexive Sufficient Criterion for `colim` -/

private theorem part2 (J : Type) [SmallCategory J] (C : Type 1) [Category.{0} C]
    [HasColimitsOfShape J C] [HasCoreflexiveEqualizers C]
    (hrefl : (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms)
    (hpres : ∀ ⦃A B : J ⥤ C⦄ (f g : A ⟶ B),
      IsCoreflexivePair f g →
        PreservesLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C)) :
    Nonempty (ComonadicLeftAdjoint (colim : (J ⥤ C) ⥤ C)) := by
  have _ : (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms := hrefl
  have _ : HasCoreflexiveEqualizers (J ⥤ C) := by
    constructor
    intro A B f g hcoref
    have hflip : ∀ j : J, HasLimit ((parallelPair f g).flip.obj j) := by
      intro j
      rcases IsCoreflexivePair.common_retraction f g with ⟨s, hfs, hgs⟩
      have _ : IsCoreflexivePair (f.app j) (g.app j) :=
        ⟨⟨s.app j,
          congrArg (fun η : A ⟶ A => η.app j) hfs,
          congrArg (fun η : A ⟶ A => η.app j) hgs⟩⟩
      have _ : HasEqualizer (f.app j) (g.app j) := inferInstance
      have _ : HasEqualizer (((parallelPair f g).flip.obj j).map WalkingParallelPairHom.left)
          (((parallelPair f g).flip.obj j).map WalkingParallelPairHom.right) := by
        dsimp
        infer_instance
      exact hasLimit_of_iso (diagramIsoParallelPair ((parallelPair f g).flip.obj j)).symm
    exact functorCategoryHasLimit (parallelPair f g)
  let _ : Comonad.PreservesLimitOfIsCoreflexivePair (colim : (J ⥤ C) ⥤ C) :=
    ⟨fun _ _ f g _ => hpres f g inferInstance⟩
  exact ⟨Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms
    (colimConstAdj (J := J) (C := C))⟩

/-! ### Part 3: Positive Discrete Case in `Type` -/

private def sigmaCocone {X : Type} (F : Discrete X ⥤ Type) : Cocone F where
  pt := Σ x : X, F.obj ⟨x⟩
  ι :=
    { app := fun ⟨x⟩ => TypeCat.ofHom (fun a => ⟨x, a⟩)
      naturality := fun {j₁ j₂} f => by
        rcases j₁ with ⟨x₁⟩
        rcases j₂ with ⟨x₂⟩
        cases Discrete.eq_of_hom f
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        subst hf
        ext a
        simp }

private def sigmaCoconeIsColimit {X : Type} (F : Discrete X ⥤ Type) :
    IsColimit (sigmaCocone F) where
  desc s := TypeCat.ofHom (fun p => s.ι.app ⟨p.1⟩ p.2)
  fac s j := by
    rcases j with ⟨x⟩
    ext a
    rfl
  uniq s m hm := by
    ext ⟨x, a⟩
    exact congrArg (fun f : F.obj ⟨x⟩ ⟶ s.pt => f a) (hm ⟨x⟩)

private noncomputable def sigmaIso {X : Type} (F : Discrete X ⥤ Type) :
    colimit F ≅ (Σ x : X, F.obj ⟨x⟩) :=
  colimit.isoColimitCocone ⟨sigmaCocone F, sigmaCoconeIsColimit F⟩

private def sigmaMap {X : Type} {F G : Discrete X ⥤ Type} (α : F ⟶ G) :
    (Σ x : X, F.obj ⟨x⟩) ⟶ (Σ x : X, G.obj ⟨x⟩) :=
  TypeCat.ofHom (fun p => ⟨p.1, α.app ⟨p.1⟩ p.2⟩)

private lemma sigmaIso_naturality {X : Type} {F G : Discrete X ⥤ Type} (α : F ⟶ G) :
    (colim : (Discrete X ⥤ Type) ⥤ Type).map α ≫ (sigmaIso G).hom =
      (sigmaIso F).hom ≫ sigmaMap α := by
  apply colimit.hom_ext
  rintro ⟨x⟩
  have hF : colimit.ι F ⟨x⟩ ≫ (sigmaIso F).hom = (sigmaCocone F).ι.app ⟨x⟩ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) (sigmaCoconeIsColimit F) ⟨x⟩
  have hG : colimit.ι G ⟨x⟩ ≫ (sigmaIso G).hom = (sigmaCocone G).ι.app ⟨x⟩ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) (sigmaCoconeIsColimit G) ⟨x⟩
  rw [← Category.assoc, colimit.ι_map, Category.assoc, hG, ← Category.assoc, hF]
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private lemma discrete_colim_reflectsIso (X : Type) :
    (colim : (Discrete X ⥤ Type) ⥤ Type).ReflectsIsomorphisms := by
  constructor
  intro F G α hα
  have hsig : IsIso (sigmaMap α) := by
    have h : sigmaMap α =
        (sigmaIso F).inv ≫ (colim : (Discrete X ⥤ Type) ⥤ Type).map α ≫ (sigmaIso G).hom := by
      rw [sigmaIso_naturality, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  have hbij : Function.Bijective (sigmaMap α) := (isIso_iff_bijective (sigmaMap α)).mp hsig
  have happ : ∀ j : Discrete X, IsIso (α.app j) := by
    rintro ⟨x⟩
    rw [isIso_iff_bijective]
    constructor
    · intro a₁ a₂ ha
      have heq : sigmaMap α ⟨x, a₁⟩ = sigmaMap α ⟨x, a₂⟩ := by
        simp [sigmaMap, ha]
      have hp := hbij.1 heq
      exact eq_of_heq (Sigma.mk.inj hp).2
    · intro b
      rcases hbij.2 ⟨x, b⟩ with ⟨⟨x', a⟩, hxa⟩
      simp only [sigmaMap, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at hxa
      have hx : x' = x := (Sigma.mk.inj hxa).1
      subst hx
      exact ⟨a, eq_of_heq (Sigma.mk.inj hxa).2⟩
  exact NatIso.isIso_of_isIso_app α

private def pointwiseEqFunctor {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    Discrete X ⥤ Type where
  obj j := {a : F.obj j // f.app j a = g.app j a}
  map {j₁ j₂} u := by
    rcases j₁ with ⟨x₁⟩
    rcases j₂ with ⟨x₂⟩
    cases Discrete.eq_of_hom u
    exact 𝟙 _
  map_id j := by rcases j with ⟨x⟩; rfl
  map_comp {j₁ j₂ j₃} u v := by
    rcases j₁ with ⟨x₁⟩
    rcases j₂ with ⟨x₂⟩
    rcases j₃ with ⟨x₃⟩
    cases Discrete.eq_of_hom u
    cases Discrete.eq_of_hom v
    rfl

private def pointwiseEqι {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    pointwiseEqFunctor f g ⟶ F where
  app _ := TypeCat.ofHom (fun a => a.1)
  naturality {j₁ j₂} u := by
    rcases j₁ with ⟨x₁⟩
    rcases j₂ with ⟨x₂⟩
    cases Discrete.eq_of_hom u
    have hu : u = 𝟙 _ := Subsingleton.elim _ _
    subst hu
    ext a
    simp [pointwiseEqFunctor]

private lemma pointwiseEq_condition {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    pointwiseEqι f g ≫ f = pointwiseEqι f g ≫ g := by
  ext ⟨x⟩ a
  exact a.2

private def pointwiseEqFork {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    Fork f g :=
  Fork.ofι (pointwiseEqι f g) (pointwiseEq_condition f g)

private def pointwiseEqIsLimit {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    IsLimit (pointwiseEqFork f g) :=
  Fork.IsLimit.mk _
    (fun s =>
      { app := fun j => TypeCat.ofHom (fun x =>
          ⟨s.ι.app j x,
            congrArg (fun η : s.pt ⟶ G => η.app j x) s.condition⟩)
        naturality := fun {j₁ j₂} u => by
          rcases j₁ with ⟨x₁⟩
          rcases j₂ with ⟨x₂⟩
          cases Discrete.eq_of_hom u
          have hu : u = 𝟙 _ := Subsingleton.elim _ _
          subst hu
          ext a
          simp })
    (fun _ => by ext j a; rfl)
    (fun s m hm => by
      ext j a
      apply Subtype.ext
      exact congrArg (fun η : s.pt ⟶ F => η.app j a) hm)

private lemma sigmaFork_cond {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G)
    (s : Cone (parallelPair f g ⋙ (colim : (Discrete X ⥤ Type) ⥤ Type))) (z : s.pt) :
    let p := ((s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z)
    f.app ⟨p.1⟩ p.2 = g.app ⟨p.1⟩ p.2 := by
  dsimp only
  have hw : s.π.app WalkingParallelPair.zero ≫
      (colim : (Discrete X ⥤ Type) ⥤ Type).map f =
      s.π.app WalkingParallelPair.zero ≫
      (colim : (Discrete X ⥤ Type) ⥤ Type).map g :=
    (s.w WalkingParallelPairHom.left).trans (s.w WalkingParallelPairHom.right).symm
  have hcomp : s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom ≫ sigmaMap f =
      s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom ≫ sigmaMap g := by
    rw [← sigmaIso_naturality f, ← sigmaIso_naturality g, ← Category.assoc, ← Category.assoc, hw]
  have h1 : sigmaMap f ((s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z) =
      sigmaMap g ((s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z) :=
    congrArg (fun φ : s.pt ⟶ (Σ x : X, G.obj ⟨x⟩) => φ z) hcomp
  exact eq_of_heq (Sigma.mk.inj h1).2

private noncomputable def sigmaForkLiftSig {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G)
    (s : Cone (parallelPair f g ⋙ (colim : (Discrete X ⥤ Type) ⥤ Type))) :
    s.pt ⟶ (Σ x : X, (pointwiseEqFunctor f g).obj ⟨x⟩) :=
  TypeCat.ofHom (fun z =>
    let p := (s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z
    ⟨p.1, ⟨p.2, sigmaFork_cond f g s z⟩⟩)

private noncomputable def sigmaForkLift {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G)
    (s : Cone (parallelPair f g ⋙ (colim : (Discrete X ⥤ Type) ⥤ Type))) :
    s.pt ⟶ colimit (pointwiseEqFunctor f g) :=
  sigmaForkLiftSig f g s ≫ (sigmaIso (pointwiseEqFunctor f g)).inv

private noncomputable def sigmaForkIsLimit {X : Type} {F G : Discrete X ⥤ Type} (f g : F ⟶ G) :
    IsLimit ((colim : (Discrete X ⥤ Type) ⥤ Type).mapCone (pointwiseEqFork f g)) where
  lift s := sigmaForkLift f g s
  fac s j := by
    have hzero : sigmaForkLift f g s ≫
        (colim : (Discrete X ⥤ Type) ⥤ Type).map (pointwiseEqι f g) =
        s.π.app WalkingParallelPair.zero := by
      apply (cancel_mono (sigmaIso F).hom).mp
      rw [Category.assoc, sigmaIso_naturality, sigmaForkLift, Category.assoc, Iso.inv_hom_id_assoc]
      apply ConcreteCategory.hom_ext
      intro z
      rfl
    cases j with
    | zero => exact hzero
    | one =>
      change sigmaForkLift f g s ≫
          (colim : (Discrete X ⥤ Type) ⥤ Type).map (pointwiseEqι f g ≫ f) =
        s.π.app WalkingParallelPair.one
      rw [Functor.map_comp, ← Category.assoc, hzero]
      exact s.w WalkingParallelPairHom.left
  uniq s m hm := by
    let m' : s.pt ⟶ colimit (pointwiseEqFunctor f g) := m
    change m' = sigmaForkLift f g s
    apply (cancel_mono (sigmaIso (pointwiseEqFunctor f g)).hom).mp
    rw [sigmaForkLift, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ConcreteCategory.hom_ext
    intro z
    have h1 : sigmaMap (pointwiseEqι f g) ((sigmaIso (pointwiseEqFunctor f g)).hom (m' z)) =
        (sigmaIso F).hom (s.π.app WalkingParallelPair.zero z) := by
      have hcomp := congrArg (· ≫ (sigmaIso F).hom) (hm WalkingParallelPair.zero)
      change (m' ≫ (colim : (Discrete X ⥤ Type) ⥤ Type).map (pointwiseEqι f g)) ≫
          (sigmaIso F).hom = s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom at hcomp
      rw [Category.assoc, sigmaIso_naturality] at hcomp
      exact congrArg (fun φ : s.pt ⟶ (Σ x : X, F.obj ⟨x⟩) => φ z) hcomp
    rcases hp : (sigmaIso (pointwiseEqFunctor f g)).hom (m' z) with ⟨x, ⟨a, ha⟩⟩
    rw [hp] at h1
    simp only [sigmaMap, pointwiseEqι, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at h1
    change (sigmaIso (pointwiseEqFunctor f g)).hom (m' z) = sigmaForkLiftSig f g s z
    rw [hp]
    have hfst : x = ((s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z).1 :=
      (Sigma.mk.inj h1).1
    have hsnd : HEq a ((s.π.app WalkingParallelPair.zero ≫ (sigmaIso F).hom) z).2 :=
      (Sigma.mk.inj h1).2
    apply Sigma.ext hfst
    cases hfst
    exact heq_of_eq (Subtype.ext (eq_of_heq hsnd))

private theorem part3 (X : Type) :
    Nonempty (ComonadicLeftAdjoint (colim : (Discrete X ⥤ Type) ⥤ Type)) := by
  rw [part1 (Discrete X) Type]
  refine ⟨discrete_colim_reflectsIso X, fun A B f g _ => ?_⟩
  exact preservesLimit_of_preserves_limit_cone (pointwiseEqIsLimit f g) (sigmaForkIsLimit f g)

/-! ### Part 4: Counterexamples for Connected Groupoids (`BC₂`) -/

private abbrev C2 : Type := Equiv.Perm Bool

private def swapC2 : C2 := Equiv.swap false true

private lemma swapC2_ne_one : swapC2 ≠ 1 := by
  intro h
  have hfalse : swapC2 false = (1 : C2) false := congrArg (fun σ : C2 => σ false) h
  simp [swapC2] at hfalse

private def regularC2Set : SingleObj C2 ⥤ Type where
  obj _ := C2
  map g := TypeCat.ofHom (fun x : C2 => let g' : C2 := g; g' * x)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact one_mul x
  map_comp f g := by
    let f' : C2 := f
    let g' : C2 := g
    apply ConcreteCategory.hom_ext
    intro x
    exact (mul_assoc g' f' x).symm

private def pointC2Set : SingleObj C2 ⥤ Type where
  obj _ := PUnit
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

private def regularToPoint : regularC2Set ⟶ pointC2Set where
  app _ := TypeCat.ofHom (fun _ => PUnit.unit)
  naturality _ _ _ := by ext x; rfl

private theorem part4a :
    ¬ Nonempty (ComonadicLeftAdjoint (colim : (SingleObj C2 ⥤ Type) ⥤ Type)) := by
  rintro ⟨hcom⟩
  let _ : ComonadicLeftAdjoint (colim : (SingleObj C2 ⥤ Type) ⥤ Type) := hcom
  have _ : (colim : (SingleObj C2 ⥤ Type) ⥤ Type).ReflectsIsomorphisms :=
    reflectsIso_of_comonadic (colim : (SingleObj C2 ⥤ Type) ⥤ Type)
  have hconst : ∀ g : C2,
      colimit.ι regularC2Set (SingleObj.star C2) g =
        colimit.ι regularC2Set (SingleObj.star C2) (1 : C2) := by
    intro g
    have hw := congrArg (fun φ : C2 ⟶ colimit regularC2Set => φ (1 : C2))
      (@colimit.w _ _ _ _ regularC2Set _ (SingleObj.star C2) (SingleObj.star C2) g)
    change colimit.ι regularC2Set (SingleObj.star C2) (g * (1 : C2)) =
      colimit.ι regularC2Set (SingleObj.star C2) (1 : C2) at hw
    rwa [mul_one] at hw
  have hcolim_iso : IsIso ((colim : (SingleObj C2 ⥤ Type) ⥤ Type).map regularToPoint) := by
    refine ⟨⟨TypeCat.ofHom (fun _ => colimit.ι regularC2Set (SingleObj.star C2) (1 : C2)), ?_, ?_⟩⟩
    · apply colimit.hom_ext
      intro j
      cases j
      ext g
      exact (hconst g).symm
    · apply colimit.hom_ext
      intro j
      cases j
      ext u
      cases u
      exact congrArg (fun φ : C2 ⟶ colimit pointC2Set => φ (1 : C2))
        (colimit.ι_map regularToPoint (SingleObj.star C2))
  have hη : IsIso regularToPoint := isIso_of_reflects_iso regularToPoint colim
  have happ : IsIso (regularToPoint.app (SingleObj.star C2)) := inferInstance
  have hinj : Function.Injective (regularToPoint.app (SingleObj.star C2)) :=
    ((isIso_iff_bijective _).mp happ).1
  exact swapC2_ne_one (hinj rfl)

private def sgnVal (K : Type) [Field K] (g : C2) : K :=
  if g false then -1 else 1

private lemma sgnVal_one (K : Type) [Field K] : sgnVal K 1 = 1 := by
  simp [sgnVal]

private lemma sgnVal_swap (K : Type) [Field K] : sgnVal K swapC2 = -1 := by
  simp [sgnVal, swapC2]

private lemma sgnVal_mul (K : Type) [Field K] (f g : C2) :
    sgnVal K (f * g) = sgnVal K f * sgnVal K g := by
  have hcases : ∀ h : C2, h = 1 ∨ h = swapC2 := by
    intro h
    cases hf : h false with
    | false =>
      left
      ext b
      cases b with
      | false => exact hf
      | true =>
        cases ht : h true with
        | true => rfl
        | false =>
          have : true = false := h.injective (ht.trans hf.symm)
          cases this
    | true =>
      right
      ext b
      cases b with
      | false => rw [hf]; rfl
      | true =>
        cases ht : h true with
        | false => rfl
        | true =>
          have : true = false := h.injective (ht.trans hf.symm)
          cases this
  rcases hcases f with rfl | rfl <;> rcases hcases g with rfl | rfl <;>
    simp [sgnVal, swapC2]

private def signRep (K : Type) [Field K] : SingleObj C2 ⥤ ModuleCat K where
  obj _ := ModuleCat.of K K
  map g := ModuleCat.ofHom (LinearMap.lsmul K K (let g' : C2 := g; sgnVal K g'))
  map_id _ := by
    ext
    change sgnVal K 1 * 1 = 1
    rw [sgnVal_one, mul_one]
  map_comp f g := by
    let f' : C2 := f
    let g' : C2 := g
    ext
    change sgnVal K (g' * f') * 1 = sgnVal K g' * (sgnVal K f' * 1)
    rw [sgnVal_mul, mul_one, mul_one]

private def zeroRep (K : Type) [Field K] : SingleObj C2 ⥤ ModuleCat K where
  obj _ := ModuleCat.of K PUnit
  map _ := 0
  map_id _ := by ext
  map_comp _ _ := by ext

private def signToZero (K : Type) [Field K] : signRep K ⟶ zeroRep K where
  app _ := 0
  naturality _ _ _ := by simp

private theorem part4b (K : Type) [Field K] [NeZero (2 : K)] :
    ¬ Nonempty (ComonadicLeftAdjoint
      (colim : (SingleObj C2 ⥤ ModuleCat K) ⥤ ModuleCat K)) := by
  rintro ⟨hcom⟩
  let _ : ComonadicLeftAdjoint (colim : (SingleObj C2 ⥤ ModuleCat K) ⥤ ModuleCat K) := hcom
  have _ : (colim : (SingleObj C2 ⥤ ModuleCat K) ⥤ ModuleCat K).ReflectsIsomorphisms :=
    reflectsIso_of_comonadic (colim : (SingleObj C2 ⥤ ModuleCat K) ⥤ ModuleCat K)
  have hι_zero : colimit.ι (signRep K) (SingleObj.star C2) = 0 := by
    let ι0 : ModuleCat.of K K ⟶ colimit (signRep K) := colimit.ι (signRep K) (SingleObj.star C2)
    change ι0 = 0
    ext
    have hw : ι0 (sgnVal K swapC2 * (1 : K)) = ι0 (1 : K) :=
      congrArg (fun f : ModuleCat.of K K ⟶ colimit (signRep K) => f (1 : K))
        (@colimit.w _ _ _ _ (signRep K) _ (SingleObj.star C2) (SingleObj.star C2) swapC2)
    rw [sgnVal_swap, neg_one_mul, map_neg] at hw
    have h2 : (2 : K) • ι0 (1 : K) = 0 := by
      rw [two_smul]
      have hadd := congrArg (fun y => y + ι0 (1 : K)) hw
      simpa [neg_add_cancel] using hadd.symm
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    have hmul := congrArg (fun y => (2 : K)⁻¹ • y) h2
    simp only [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_zero] at hmul
    exact hmul
  have hid_zero : 𝟙 (colimit (signRep K)) = 0 := by
    apply colimit.hom_ext
    intro j
    cases j
    change colimit.ι (signRep K) (SingleObj.star C2) ≫ 𝟙 _ =
      colimit.ι (signRep K) (SingleObj.star C2) ≫ 0
    rw [hι_zero, zero_comp, zero_comp]
  have hcolim_iso : IsIso ((colim : (SingleObj C2 ⥤ ModuleCat K) ⥤ ModuleCat K).map (signToZero K)) := by
    refine ⟨⟨0, ?_, ?_⟩⟩
    · simp [hid_zero]
    · apply colimit.hom_ext
      intro j
      cases j
      ext x
      have hx : x = 0 := rfl
      rw [hx, map_zero, map_zero]
  have hη : IsIso (signToZero K) := isIso_of_reflects_iso (signToZero K) colim
  have happ : IsIso ((signToZero K).app (SingleObj.star C2)) := inferInstance
  let f0 : ModuleCat.of K K ⟶ ModuleCat.of K PUnit := (signToZero K).app (SingleObj.star C2)
  have _ : IsIso f0 := happ
  have hinv : (f0 ≫ inv f0) (1 : K) = (𝟙 (ModuleCat.of K K)) (1 : K) :=
    congrArg (fun f : ModuleCat.of K K ⟶ ModuleCat.of K K => f (1 : K)) (IsIso.hom_inv_id f0)
  have hzero : f0 = 0 := rfl
  rw [hzero, zero_comp] at hinv
  exact zero_ne_one hinv

end OMA.P_mo_332905

theorem OMA.solution : type_of% @OMA.S_mo_332905.main :=
  ⟨OMA.P_mo_332905.part1,
   OMA.P_mo_332905.part2,
   OMA.P_mo_332905.part3,
   ⟨OMA.P_mo_332905.part4a, OMA.P_mo_332905.part4b⟩⟩
