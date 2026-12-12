import OMAStatements.S_mo_106924
import Mathlib

-- Problem: mo-106924
-- Upstream: https://mathoverflow.net/questions/106924
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty


namespace OMA.Aux_mo_106924

universe u

open Cardinal

/-- Take the image of a subset when the map is injective on it, and send it to the base point otherwise. -/
noncomputable def subsetMap {X Y : Type u} (f : X → Y) : Option (Set X) → Option (Set Y)
  | none => none
  | some S => by
      classical
      exact if Set.InjOn f S then some (f '' S) else none

theorem injOn_comp_iff {X Y Z : Type u} (f : X → Y) (g : Y → Z) (S : Set X) :
    Set.InjOn (g ∘ f) S ↔ Set.InjOn f S ∧ Set.InjOn g (f '' S) := by
  constructor
  · intro h
    refine ⟨fun _ ha _ hb e => h ha hb (congrArg g e), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact congrArg f (h ha hb e)
  · rintro ⟨hf, hg⟩
    exact hg.comp hf (fun a ha => ⟨a, ha, rfl⟩)

noncomputable def subsets : Type u ⥤ Type u where
  obj X := Option (Set X)
  map f := TypeCat.ofHom (subsetMap f)
  map_id X := by
    classical
    apply TypeCat.homEquiv.injective
    funext x
    cases x with
    | none => rfl
    | some S =>
      change (if Set.InjOn id S then some (id '' S) else none) = some S
      simp [Set.InjOn]
  map_comp f g := by
    classical
    apply TypeCat.homEquiv.injective
    funext x
    cases x with
    | none => rfl
    | some S =>
      change subsetMap (g ∘ f) (some S) = subsetMap g (subsetMap f (some S))
      by_cases hf : Set.InjOn f S <;> by_cases hg : Set.InjOn g (f '' S) <;>
        simp [subsetMap, injOn_comp_iff, hf, hg, Set.image_image]

noncomputable def keepCardinal (k : Cardinal.{u}) {X : Type u} :
    Option (Set X) → Option (Set X)
  | none => none
  | some S => by
      classical
      exact if Cardinal.mk ↥S = k then some S else none

/-- Retaining subsets of a fixed cardinality commutes with injective images. -/
noncomputable def selectCardinal (k : Cardinal.{u}) : subsets.{u} ⟶ subsets.{u} where
  app X := TypeCat.ofHom (keepCardinal k)
  naturality {X Y} f := by
    classical
    apply TypeCat.homEquiv.injective
    funext x
    cases x with
    | none => rfl
    | some S =>
      change keepCardinal k (subsetMap f (some S)) = subsetMap f (keepCardinal k (some S))
      by_cases hf : Set.InjOn f S
      · have hk : Cardinal.mk ↥(f '' S) = Cardinal.mk ↥S :=
          (Cardinal.mk_congr (hf.bijOn_image.equiv f)).symm
        by_cases hs : Cardinal.mk ↥S = k <;> simp [subsetMap, keepCardinal, hf, hs, hk]
      · by_cases hs : Cardinal.mk ↥S = k <;> simp [subsetMap, keepCardinal, hf, hs]

theorem selectCardinal_injective : Function.Injective selectCardinal.{u} := by
  classical
  intro a b h
  by_contra hab
  have e := congrArg (fun t : subsets.{u} ⟶ subsets.{u} =>
    t.app a.out (some (Set.univ : Set a.out))) h
  change keepCardinal a (some (Set.univ : Set a.out)) =
    keepCardinal b (some (Set.univ : Set a.out)) at e
  simp [keepCardinal, Cardinal.mk_univ, Cardinal.mk_out, hab] at e

section Model

variable (C : Type*) [Category C]

local instance : CategoryWithFibrations C := ⟨⊤⟩
local instance : CategoryWithCofibrations C := ⟨isomorphisms C⟩
local instance : CategoryWithWeakEquivalences C := ⟨⊤⟩

theorem leftIsoFactorization :
    HasFunctorialFactorization (isomorphisms C) (⊤ : MorphismProperty C) := by
  refine ⟨⟨{
    Z := Arrow.leftFunc
    i := 𝟙 _
    p := Arrow.leftToRight
    hi := fun f => by change IsIso (𝟙 f.left); infer_instance
    hp := fun _ => trivial }⟩⟩

local instance : HasFunctorialFactorization (trivialCofibrations C) (fibrations C) := by
  change HasFunctorialFactorization (isomorphisms C ⊓ ⊤) ⊤
  rw [inf_top_eq]
  exact leftIsoFactorization C

local instance : HasFunctorialFactorization (cofibrations C) (trivialFibrations C) := by
  change HasFunctorialFactorization (isomorphisms C) (⊤ ⊓ ⊤)
  rw [inf_top_eq]
  exact leftIsoFactorization C

abbrev simpleModel [HasFiniteLimits C] [HasFiniteColimits C] : ModelCategory C where
  cm2 := by change (⊤ : MorphismProperty C).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (⊤ : MorphismProperty C).IsStableUnderRetracts; exact ⟨fun _ _ => trivial⟩
  cm3b := by change (⊤ : MorphismProperty C).IsStableUnderRetracts; exact ⟨fun _ _ => trivial⟩
  cm3c := by change (isomorphisms C).IsStableUnderRetracts; infer_instance
  cm4a := by
    intro A B X Y i p hi _ _
    have : IsIso i := hi.mem
    infer_instance
  cm4b := by
    intro A B X Y i p hi _ _
    have : IsIso i := hi.mem
    infer_instance

end Model

theorem typeConditions : OMA.S_mo_106924.HoveyConditions.{u} (Type u) (simpleModel (Type u)) where
  localSmall := inferInstance
  limits := inferInstance
  colimits := inferInstance
  factorTrivialCofibration := by
    change HasFunctorialFactorization (isomorphisms (Type u) ⊓ ⊤) ⊤
    rw [inf_top_eq]
    exact leftIsoFactorization (Type u)
  factorTrivialFibration := by
    change HasFunctorialFactorization (isomorphisms (Type u)) (⊤ ⊓ ⊤)
    rw [inf_top_eq]
    exact leftIsoFactorization (Type u)

theorem noEndofunctorConditions (N : ModelCategory (Type u ⥤ Type u)) :
    ¬ (OMA.S_mo_106924.HoveyConditions.{u} (Type u ⥤ Type u) N ∨
       OMA.S_mo_106924.HoveyConditions.{u + 1} (Type u ⥤ Type u) N) := by
  rintro (h | h)
  · have := h.localSmall
    exact not_small_cardinal.{u} (small_of_injective selectCardinal_injective.{u})
  · have := h.limits
    -- In the larger universe the endofunctor category is small, so products force thinness.
    have : Quiver.IsThin (Type u ⥤ Type u) := inferInstance
    have : Subsingleton Cardinal.{u} :=
      Function.Injective.subsingleton selectCardinal_injective.{u}
    exact zero_ne_one (Subsingleton.elim (0 : Cardinal.{u}) 1)

end OMA.Aux_mo_106924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106924.main) := by
  intro h
  obtain ⟨N, hN, _⟩ := h _ _ OMA.Aux_mo_106924.typeConditions
  exact OMA.Aux_mo_106924.noEndofunctorConditions N hN
