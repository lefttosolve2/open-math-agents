import OMAStatements.S_mo_139923

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf

universe u v

namespace OMA.S_mo_139923

variable {C : Type u} [Category.{v} C] {ι : Type v}

private theorem extendsTo_iff_leftLifting [HasTerminal C] (J : ι → C) (g : Arrow C) :
    ExtendsTo J g ↔ ∀ i : ι, HasLiftingProperty g.hom (terminal.from (J i)) := by
  constructor
  · intro h i
    constructor
    intro u v sq
    obtain ⟨k, hk⟩ := h i u
    exact CommSq.HasLift.mk' ⟨k, hk, terminal.hom_ext _ _⟩
  · intro h i u
    let sq : CommSq u g.hom (terminal.from (J i)) (terminal.from g.right) :=
      ⟨terminal.hom_ext _ _⟩
    have := (h i).sq_hasLift sq
    exact ⟨sq.lift, sq.fac_left⟩

private theorem hasLimitsOfLocallyPresentable [IsLocallyPresentable.{v} C] :
    HasLimitsOfSize.{v,v} C := by
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  let D := (isCardinalPresentable C κ).FullSubcategory
  let A : SmallModel.{v} D ⥤ C :=
    (equivSmallModel.{v} D).inverse ⋙ (isCardinalPresentable C κ).ι
  let Y : SmallModel.{v} D ⥤ (SmallModel.{v} D)ᵒᵖ ⥤ Type v := uliftYoneda.{v}
  let R : C ⥤ (SmallModel.{v} D)ᵒᵖ ⥤ Type v := restrictedULiftYoneda.{v} A
  have : A.IsDense := inferInstanceAs
    ((equivSmallModel.{v} D).inverse ⋙ (isCardinalPresentable C κ).ι).IsDense
  let : Reflective R := {
    toFull := inferInstanceAs (restrictedULiftYoneda.{v} A).Full
    toFaithful := inferInstanceAs (restrictedULiftYoneda.{v} A).Faithful
    L := Y.leftKanExtension A
    adj := Presheaf.uliftYonedaAdjunction (Y.leftKanExtension A) (Y.leftKanExtensionUnit A) }
  exact hasLimits_of_reflective R

private theorem singletonRightSolutionSetOfProducts [HasProducts.{v} C] (J : ι → C) :
    HasSingletonRightSolutionSet J := by
  classical
  intro f
  let I := Option (Σ i : ι, f.left ⟶ J i)
  let F : I → C := fun j => j.elim f.right (fun ij => J ij.1)
  let c : (j : I) → (f.left ⟶ F j) := fun j =>
    match j with
    | none => f.hom
    | some ij => ij.2
  let g := Arrow.mk (Pi.lift c)
  have hs : (𝟙 f.left) ≫ f.hom = g.hom ≫ Pi.π F none := by
    change (𝟙 f.left) ≫ f.hom = Pi.lift c ≫ Pi.π F none
    rw [Category.id_comp, Pi.lift_π]
  let s : g ⟶ f := Arrow.homMk (𝟙 f.left) (Pi.π F none) hs
  refine ⟨g, ?_, s, ?_⟩
  · intro i h
    exact ⟨Pi.π F (some ⟨i, h⟩), Pi.lift_π c (some ⟨i, h⟩)⟩
  · intro p hp q
    choose lift hlift using fun (ij : Σ i : ι, f.left ⟶ J i) => hp ij.1 (q.left ≫ ij.2)
    let d : (j : I) → (p.right ⟶ F j) := fun j =>
      match j with
      | none => q.right
      | some ij => lift ij
    have ht : q.left ≫ g.hom = p.hom ≫ Pi.lift d := by
      apply Pi.hom_ext
      intro j
      change (q.left ≫ Pi.lift c) ≫ Pi.π F j = (p.hom ≫ Pi.lift d) ≫ Pi.π F j
      simp only [Category.assoc, Pi.lift_π]
      cases j with
      | none => exact q.w
      | some ij => exact (hlift ij).symm
    refine ⟨Arrow.homMk q.left (Pi.lift d) ht, Arrow.hom_ext _ _ ?_ ?_⟩
    · change q.left ≫ 𝟙 f.left = q.left
      simp
    · change Pi.lift d ≫ Pi.π F none = q.right
      exact Pi.lift_π d none

private theorem wellPoweredOfLocallyPresentable [IsLocallyPresentable.{v} C]
    [HasPullbacks C] : WellPowered.{v} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  apply wellPowered_of_isDetecting.{v} (𝒢 := G)
  intro X Y f hf
  have existsMap (T : C) (hT : G T) :
      Function.Bijective (fun k : T ⟶ X => k ≫ f) :=
    (Function.bijective_iff_existsUnique _).2 (hf T hT)
  have : Mono f := ⟨fun a b hab => hG.isStrongGenerator.isSeparating a b fun T hT p =>
    (existsMap T hT).1 (by simpa only [Category.assoc] using congrArg (p ≫ ·) hab)⟩
  exact hG.isStrongGenerator.isIso_of_mono f fun T hT => (existsMap T hT).2

private theorem hasImagesOfWidePullbacks [WellPowered.{v} C] [HasWidePullbacks.{v} C] :
    HasImages C := by
  classical
  constructor
  intro X Y f
  let s : Set (Subobject Y) := {P | P.Factors f}
  let smallSubobjects : Subobject Y ≃ Shrink.{v} (Subobject Y) := equivShrink _
  let J := smallSubobjects '' s
  let P (j : J) := smallSubobjects.symm j
  have hP (j : J) : (P j).Factors f := by
    obtain ⟨j, Q, hQ, rfl⟩ := j
    change Q.Factors f at hQ
    simpa [P] using hQ
  let c : Cone (Subobject.wideCospan.{v} s) :=
    WidePullbackShape.mkCone f (fun j => (P j).factorThru f (hP j))
      (fun j => (P j).factorThru_arrow f (hP j))
  let F : MonoFactorisation f := {
    I := Subobject.widePullback.{v} s
    m := Subobject.widePullbackι.{v} s
    e := limit.lift _ c
    fac := limit.lift_π c none }
  have hle (F' : MonoFactorisation f) : Subobject.mk F.m ≤ Subobject.mk F'.m := by
    change Subobject.sInf.{v} s ≤ Subobject.mk F'.m
    apply Subobject.sInf_le.{v}
    exact (Subobject.mk_factors_iff _ _).2 ⟨F'.e, F'.fac⟩
  exact HasImage.mk {
    F := F
    isImage := {
      lift := fun F' => (Subobject.underlyingIso F.m).inv ≫ Subobject.ofLEMk _ _ (hle F')
      lift_fac := fun F' => by
        rw [Category.assoc, Subobject.ofLEMk_comp]
        exact Subobject.underlyingIso_arrow F.m } }

private abbrev Coordinates (J : ι → C) (X Y : C) : Option (Σ i : ι, X ⟶ J i) → C :=
  fun j => j.elim Y (fun ij => J ij.1)

private theorem strictRightSolutionSetOfImages [HasProducts.{v} C] [WellPowered.{v} C]
    [HasPullbacks C] [HasEqualizers C] [HasImages C] (J : ι → C) :
    HasRightSolutionSets (UniquelyExtendsTo J) := by
  classical
  intro f
  let P (S : Subobject f.left) := Coordinates J (S : C) f.right
  let G := Σ (S : Subobject f.left), Σ (T : Subobject (∏ᶜ P S)),
    {m : (S : C) ⟶ (T : C) // UniquelyExtendsTo J (Arrow.mk m) ∧
      S.arrow ≫ f.hom = m ≫ T.arrow ≫ Pi.π (P S) none}
  have : Small.{v} G := by dsimp [G]; infer_instance
  let obj (x : G) := Arrow.mk x.2.2.1
  let edge (x : G) : obj x ⟶ f :=
    Arrow.homMk x.1.arrow (x.2.1.arrow ≫ Pi.π (P x.1) none) x.2.2.2.2
  let repr := (equivShrink G).symm
  refine ⟨Shrink G, obj ∘ repr, fun x => (repr x).2.2.2.1, fun x => edge (repr x), ?_⟩
  intro g hg q
  let S := imageSubobject q.left
  let a : g.left ⟶ S := factorThruImageSubobject q.left
  have ha : a ≫ S.arrow = q.left := imageSubobject_arrow_comp q.left
  let c : (j : Option (Σ i : ι, (S : C) ⟶ J i)) → ((S : C) ⟶ P S j) := fun j =>
    match j with
    | none => S.arrow ≫ f.hom
    | some ij => ij.2
  choose extension hExt using fun (ij : Σ i : ι, (S : C) ⟶ J i) => (hg ij.1).2 (a ≫ ij.2)
  let d : (j : Option (Σ i : ι, (S : C) ⟶ J i)) → (g.right ⟶ P S j) := fun j =>
    match j with
    | none => q.right
    | some ij => extension ij
  let T := imageSubobject (Pi.lift d)
  let b : g.right ⟶ T := factorThruImageSubobject (Pi.lift d)
  have hb : b ≫ T.arrow = Pi.lift d := imageSubobject_arrow_comp (Pi.lift d)
  have leftStrong : StrongEpi a := by
    dsimp [a, factorThruImageSubobject]
    infer_instance
  have sq : CommSq (g.hom ≫ b) a T.arrow (Pi.lift c) := by
    constructor
    rw [Category.assoc, hb]
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, Pi.lift_π]
    cases j with
    | none =>
      change g.hom ≫ q.right = a ≫ S.arrow ≫ f.hom
      rw [← Category.assoc, ha, q.w]
    | some ij => exact hExt ij
  let m : (S : C) ⟶ T := sq.lift
  have hm : a ≫ m = g.hom ≫ b := sq.fac_left
  have hn : m ≫ T.arrow = Pi.lift c := sq.fac_right
  have monoStrict : UniquelyExtendsTo J (Arrow.mk m) := by
    intro i
    constructor
    · intro k k' hk
      apply (cancel_epi b).1
      apply (hg i).1
      change m ≫ k = m ≫ k' at hk
      change g.hom ≫ b ≫ k = g.hom ≫ b ≫ k'
      rw [← Category.assoc, ← Category.assoc, ← hm, Category.assoc, Category.assoc, hk]
    · intro h
      refine ⟨T.arrow ≫ Pi.π (P S) (some ⟨i, h⟩), ?_⟩
      change m ≫ T.arrow ≫ Pi.π (P S) (some ⟨i, h⟩) = h
      rw [← Category.assoc, hn, Pi.lift_π]
  have hEdge : S.arrow ≫ f.hom = m ≫ T.arrow ≫ Pi.π (P S) none := by
    rw [← Category.assoc, hn, Pi.lift_π]
    rfl
  let x : G := ⟨S, T, m, monoStrict, hEdge⟩
  have hx : repr (equivShrink G x) = x := Equiv.symm_apply_apply _ _
  refine ⟨equivShrink G x, ?_⟩
  change ∃ t : g ⟶ obj (repr (equivShrink G x)), t ≫ edge (repr (equivShrink G x)) = q
  rw [hx]
  refine ⟨Arrow.homMk a b hm, Arrow.hom_ext _ _ ha ?_⟩
  change b ≫ T.arrow ≫ Pi.π (P S) none = q.right
  rw [← Category.assoc, hb, Pi.lift_π]

/-- Both lifting interpretations have right solution sets, with one square sufficient
for ordinary left lifting. -/
theorem solve [IsLocallyPresentable.{v} C] (J : ι → C) :
    HasSingletonRightSolutionSet J ∧ HasRightSolutionSets (UniquelyExtendsTo J) := by
  have := hasLimitsOfLocallyPresentable (C := C)
  have := wellPoweredOfLocallyPresentable (C := C)
  have := hasImagesOfWidePullbacks (C := C)
  exact ⟨singletonRightSolutionSetOfProducts J, strictRightSolutionSetOfImages J⟩

end OMA.S_mo_139923

theorem OMA.solution : type_of% @OMA.S_mo_139923.main := by
  intro C category ι locallyPresentable J
  exact OMA.S_mo_139923.solve J
