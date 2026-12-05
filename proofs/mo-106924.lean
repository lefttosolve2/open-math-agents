import OMAStatements.S_mo_106924

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

universe u

private theorem isoTop (C : Type (u + 1)) [Category.{u} C] :
    HasFunctorialFactorization (isomorphisms C) ⊤ :=
  ⟨⟨{ Z := Arrow.leftFunc
      i := 𝟙 _
      p := Arrow.leftToRight
      fac := Category.id_comp _
      hi := fun _ => by change IsIso (𝟙 _); infer_instance
      hp := fun _ => trivial }⟩⟩

private theorem topIso (C : Type (u + 1)) [Category.{u} C] :
    HasFunctorialFactorization (⊤ : MorphismProperty C) (isomorphisms C) :=
  ⟨⟨{ Z := Arrow.rightFunc
      i := Arrow.leftToRight
      p := 𝟙 _
      fac := Category.comp_id _
      hi := fun _ => trivial
      hp := fun _ => by change IsIso (𝟙 _); infer_instance }⟩⟩

private abbrev discreteModel (C : Type (u + 1)) [Category.{u} C]
    [HasFiniteLimits C] [HasFiniteColimits C] : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨⊤⟩
  letI : CategoryWithFibrations C := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences C := ⟨isomorphisms C⟩
  letI := isoTop C
  letI := topIso C
  letI : (⊤ : MorphismProperty C).IsStableUnderRetracts := ⟨fun _ _ => trivial⟩
  letI : (weakEquivalences C).HasTwoOutOfThreeProperty := by
    change (isomorphisms C).HasTwoOutOfThreeProperty
    infer_instance
  letI : IsWeakFactorizationSystem (isomorphisms C) (⊤ : MorphismProperty C) :=
    IsWeakFactorizationSystem.mk' _ _ fun i p hi _ => by
      have : IsIso i := hi
      infer_instance
  letI : IsWeakFactorizationSystem (⊤ : MorphismProperty C) (isomorphisms C) :=
    IsWeakFactorizationSystem.mk' _ _ fun i p _ hp => by
      have : IsIso p := hp
      infer_instance
  letI : (trivialCofibrations C).IsWeakFactorizationSystem (fibrations C) := by
    change IsWeakFactorizationSystem (⊤ ⊓ isomorphisms C) ⊤
    rw [top_inf_eq]
    infer_instance
  letI : (cofibrations C).IsWeakFactorizationSystem (trivialFibrations C) := by
    change IsWeakFactorizationSystem ⊤ (⊤ ⊓ isomorphisms C)
    rw [top_inf_eq]
    infer_instance
  exact ModelCategory.mk' C

private theorem injOn_comp_iff {X Y Z : Type u} (f : X → Y) (g : Y → Z) (s : Set X) :
    Set.InjOn (g ∘ f) s ↔ Set.InjOn f s ∧ Set.InjOn g (f '' s) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => h ha hb (congrArg g hab), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg f (h ha hb hab)
  · rintro ⟨hf, hg⟩ _ ha _ hb hab
    exact hf ha hb (hg ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ hab)

private noncomputable def subsetMap {X Y : Type u} (f : X → Y) :
    Option (Set X) → Option (Set Y)
  | none => none
  | some s => by
    classical
    exact if Set.InjOn f s then some (f '' s) else none

/-- A subset survives a map exactly when the map is injective on it. -/
private noncomputable def subsetFunctor : Type u ⥤ Type u where
  obj X := Option (Set X)
  map f := TypeCat.ofHom (subsetMap f)
  map_id X := by
    apply TypeCat.homEquiv.injective
    funext x
    change subsetMap id x = x
    cases x <;> simp [subsetMap, Set.injOn_id]
  map_comp f g := by
    classical
    apply TypeCat.homEquiv.injective
    funext x
    change subsetMap (g ∘ f) x = subsetMap g (subsetMap f x)
    cases x with
    | none => rfl
    | some s =>
      by_cases hf : Set.InjOn f s
      · simp only [subsetMap, injOn_comp_iff, hf, true_and, if_pos, Set.image_comp]
      · simp [subsetMap, injOn_comp_iff, hf]

private noncomputable def keepSize (k : Cardinal.{u}) (X : Type u) :
    Option (Set X) → Option (Set X)
  | none => none
  | some s => by
    classical
    exact if Cardinal.mk s = k then some s else none

private noncomputable def selectSize (k : Cardinal.{u}) : subsetFunctor ⟶ subsetFunctor where
  app X := TypeCat.ofHom (keepSize k X)
  naturality X Y f := by
    classical
    apply TypeCat.homEquiv.injective
    funext x
    change keepSize k Y (subsetMap f x) = subsetMap f (keepSize k X x)
    cases x with
    | none => rfl
    | some s =>
      by_cases h : Set.InjOn f s
      · rw [show subsetMap f (some s) = some (f '' s) by simp [subsetMap, h]]
        simp only [keepSize, Cardinal.mk_image_eq_of_injOn _ _ h]
        split <;> simp [subsetMap, h]
      · by_cases hs : Cardinal.mk s = k <;> simp [subsetMap, keepSize, h, hs]

private theorem selectSize_injective : Function.Injective (selectSize.{u}) := by
  intro k l h
  have e := congrArg (fun t : subsetFunctor ⟶ subsetFunctor =>
    t.app k.out (some (Set.univ : Set k.out))) h
  change keepSize k k.out (some Set.univ) = keepSize l k.out (some Set.univ) at e
  by_contra hkl
  simp [keepSize, Cardinal.mk_univ, Cardinal.mk_out, hkl] at e

private theorem end_not_locallySmall : ¬ LocallySmall.{u} (Type u ⥤ Type u) := by
  intro h
  exact not_small_cardinal (small_of_injective selectSize_injective)

private theorem no_large_coproducts : ¬ HasColimitsOfSize.{u + 1, u + 1} (Type u ⥤ Type u) := by
  classical
  intro h
  let singleton : Type u ⥤ Type u := (Functor.const (Type u)).obj PUnit.{u + 1}
  let two : Type u ⥤ Type u := (Functor.const (Type u)).obj (ULift.{u} Bool)
  let family : Cardinal.{u} → Type u ⥤ Type u := fun _ => singleton
  let point (k : Cardinal.{u}) : (∐ family).obj PUnit.{u + 1} :=
    (Sigma.ι family k).app PUnit.{u + 1} PUnit.unit
  have point_injective : Function.Injective point := by
    intro k l e
    by_contra hkl
    let leg (j : Cardinal.{u}) : family j ⟶ two :=
      (Functor.const (Type u)).map (TypeCat.ofHom (fun _ => ULift.up (decide (j = k))))
    have readPoint (j : Cardinal.{u}) :
        (Sigma.desc leg).app PUnit.{u + 1} (point j) = ULift.up (decide (j = k)) := by
      change ((Sigma.ι family j ≫ Sigma.desc leg).app PUnit.{u + 1}) PUnit.unit = _
      rw [Sigma.ι_desc]
      rfl
    have eql := congrArg ((Sigma.desc leg).app PUnit.{u + 1} : _ → _) e
    rw [readPoint, readPoint] at eql
    simpa [Ne.symm hkl] using congrArg ULift.down eql
  exact not_small_cardinal.{u, 0} (small_of_injective point_injective)

private theorem setsHovey :
    OMA.S_mo_106924.HoveyConditions.{u} (Type u) (discreteModel (Type u)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · change HasFunctorialFactorization (⊤ ⊓ isomorphisms (Type u)) ⊤
    rw [top_inf_eq]
    exact isoTop (Type u)
  · change HasFunctorialFactorization ⊤ (⊤ ⊓ isomorphisms (Type u))
    rw [top_inf_eq]
    exact topIso (Type u)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106924.main) := by
  intro h
  obtain ⟨_, hN | hN, _⟩ := h (Type _) (discreteModel _) setsHovey
  · exact end_not_locallySmall hN.localSmall
  · exact no_large_coproducts hN.colimits
