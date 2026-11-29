import OMAStatements.S_mo_194609
import Mathlib

/-!
Disproof for mo-194609. The concrete category is the category of topological spaces over the
category of sets (types of a universe `u`), and the full subcategory is that of the indiscrete
spaces.

* It is concretely reflective: the reflection arrow of a space `T` is the identity map of the
  points of `T` into the indiscrete space on the same points.
* It is not finally dense: every continuous map from an indiscrete space to the Sierpinski space
  is constant, hence stays continuous when the Sierpinski space is given the discrete topology.
  If a sink of such maps were final, the identity map from the Sierpinski space to the discrete
  space on its two points would be continuous, which it is not: the set consisting of the point
  False alone is not open.

The Sierpinski space is `Prop` with its Mathlib topology, lifted to the universe `u` by `ULift`.
-/

namespace OMA.P_mo_194609
open CategoryTheory OMA.S_mo_194609 Topology
universe u

/-- The property of being an indiscrete space. -/
def Indisc : ObjectProperty TopCat.{u} := fun T => T.str = ⊤

/-- The indiscrete space on the points of `T`. -/
def ind (T : TopCat.{u}) : TopCat.{u} := @TopCat.of T.carrier ⊤

/-- The identity map from `T` to the indiscrete space on its points. -/
def toInd (T : TopCat.{u}) : T ⟶ ind T :=
  ConcreteCategory.ofHom (C := TopCat) (X := T) (Y := ind T)
    (@ContinuousMap.mk T.carrier T.carrier T.str ⊤ id continuous_top)

lemma concretelyReflective : ConcretelyReflective (forget TopCat.{u}) Indisc := by
  intro T
  refine ⟨ind T, toInd T, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro a' ha' f
    have hc : @Continuous T.carrier a'.carrier ⊤ a'.str (fun x => f x) := by
      have h1 : a'.str = ⊤ := ha'
      rw [h1]
      exact continuous_top
    refine ⟨ConcreteCategory.ofHom (C := TopCat) (X := ind T) (Y := a')
      (@ContinuousMap.mk T.carrier a'.carrier ⊤ a'.str (fun x => f x) hc), ?_, ?_⟩
    · ext x
      rfl
    · intro g hg
      subst hg
      ext x
      rfl
  · ext x
    rfl

/-- The Sierpinski space, lifted to the universe `u`. -/
def S : TopCat.{u} := TopCat.of (ULift.{u} Prop)

/-- The discrete space on the points of the Sierpinski space. -/
def D : TopCat.{u} := @TopCat.of (ULift.{u} Prop) ⊥

lemma const_of_indisc {α : Type u} (f : α → ULift.{u} Prop)
    (hf : @Continuous α (ULift.{u} Prop) ⊤ _ f) (x y : α) : f x = f y := by
  have ho : IsOpen[⊤] (f ⁻¹' (ULift.down ⁻¹' {True})) :=
    continuous_def.1 hf _ (isOpen_singleton_true.preimage continuous_uliftDown)
  rw [TopologicalSpace.isOpen_top_iff] at ho
  have key : ∀ z : α, (f z).down ↔ (f x).down := by
    intro z
    rcases ho with h | h
    · have hz : z ∉ f ⁻¹' (ULift.down ⁻¹' {True}) := by rw [h]; exact fun h => h
      have hx : x ∉ f ⁻¹' (ULift.down ⁻¹' {True}) := by rw [h]; exact fun h => h
      simp at hz hx
      tauto
    · have hz : z ∈ f ⁻¹' (ULift.down ⁻¹' {True}) := by rw [h]; trivial
      have hx : x ∈ f ⁻¹' (ULift.down ⁻¹' {True}) := by rw [h]; trivial
      simp at hz hx
      tauto
  apply ULift.ext
  exact propext (key y).symm

lemma continuous_bot_of_indisc {α : Type u} (t : TopologicalSpace α) (ht : t = ⊤)
    (g : α → ULift.{u} Prop) (hg : @Continuous α (ULift.{u} Prop) t _ g) :
    @Continuous α (ULift.{u} Prop) t ⊥ g := by
  subst ht
  refine continuous_def.2 fun s _ => ?_
  rw [TopologicalSpace.isOpen_top_iff]
  by_cases hs : ∃ x, g x ∈ s
  · obtain ⟨x, hx⟩ := hs
    right
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rw [const_of_indisc g hg y x]
    exact hx
  · left
    ext y
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact fun hy => hs ⟨y, hy⟩

lemma not_finallyDense : ¬ FinallyDense (forget TopCat.{u}) Indisc := by
  intro h
  obtain ⟨ι, a, f, hP, hfin⟩ := h S
  have hlift : ∀ i, ∃ h : a i ⟶ D,
      (forget TopCat.{u}).map h = (forget TopCat.{u}).map (f i) ≫ 𝟙 _ := by
    intro i
    have h1 : (a i).str = ⊤ := hP i
    have hc : @Continuous (a i).carrier (ULift.{u} Prop) (a i).str ⊥ (fun x => (f i).hom x) :=
      continuous_bot_of_indisc _ h1 _ (f i).hom.continuous
    refine ⟨ConcreteCategory.ofHom (C := TopCat) (X := a i) (Y := D)
      (@ContinuousMap.mk (a i).carrier (ULift.{u} Prop) (a i).str ⊥ (fun x => (f i).hom x) hc), ?_⟩
    ext x
    rfl
  obtain ⟨k, hk⟩ := hfin D (𝟙 _) hlift
  have hk' : ∀ x : ULift.{u} Prop, k.hom x = x := fun x =>
    congrArg (fun m => (ConcreteCategory.hom m) x) hk
  have hc : @Continuous Prop (ULift.{u} Prop) _ ⊥ (fun p => k.hom ⟨p⟩) :=
    k.hom.continuous.comp continuous_uliftUp
  have ho : IsOpen ((fun p => k.hom ⟨p⟩) ⁻¹' {(ULift.up False : ULift.{u} Prop)}) :=
    continuous_def.1 hc _ trivial
  have hm := ho.mem_nhds (x := False) (hk' ⟨False⟩)
  rw [nhds_false, Filter.mem_top] at hm
  have ht : True ∈ ((fun p => k.hom ⟨p⟩) ⁻¹' {(ULift.up False : ULift.{u} Prop)}) := by
    rw [hm]
    trivial
  have ht' : k.hom ⟨True⟩ = (ULift.up False : ULift.{u} Prop) := ht
  rw [hk'] at ht'
  have h2 : True = False := congrArg ULift.down ht'
  exact h2.mp trivial

end OMA.P_mo_194609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := by
  intro h
  exact OMA.P_mo_194609.not_finallyDense
    (h TopCat (Type _) (CategoryTheory.forget TopCat) OMA.P_mo_194609.Indisc
      OMA.P_mo_194609.concretelyReflective)
