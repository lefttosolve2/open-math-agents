import Mathlib

/-!
# MathOverflow 509689

Source: https://mathoverflow.net/questions/509689

Following Freyd, a presheaf `P : Aᵒᵖ ⥤ Type` is petty if it is a regular
quotient of a coproduct of representables, and lucid if it is petty and
the equalizer of any parallel pair of maps from a petty presheaf into `P`
is again petty.

The category of petty presheaves is known (Lack–Tendas) to be the free
cocompletion under small colimits and large cointersections of regular
epimorphisms. The question is whether the assignment sending a
(possibly large) category `A` to its category of lucid presheaves is
likewise a free cocompletion under some class of weights.

A colimit weight on `J` is a presheaf. Its category of elements projects to
`J` after taking the opposite of the usual projection for a covariant functor.
A class of weights is an arbitrary predicate on weights. The size of the
weights is independent of the small hom sets of the source category.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_509689

universe v u

/-- A presheaf is petty if it is a regular quotient of a coproduct of
representable presheaves. -/
def IsPetty {A : Type u} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  ∃ (I : Type v) (As : I → A)
    (_ : HasCoproduct (fun i => yoneda.obj (As i)))
    (π : (∐ fun i => yoneda.obj (As i)) ⟶ P),
      Nonempty (RegularEpi π)

/-- A petty presheaf is lucid if equalizers of maps into it from petty
presheaves remain petty. -/
def IsLucid {A : Type u} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  IsPetty P ∧
    ∀ (Q : Aᵒᵖ ⥤ Type v) (φ ψ : Q ⟶ P),
      IsPetty Q →
        (∃ _ : HasEqualizer φ ψ, IsPetty (equalizer φ ψ))

/-- The full subcategory of lucid presheaves on `A`. -/
abbrev LucidPresheaf (A : Type u) [Category.{v} A] :=
  ObjectProperty.FullSubcategory (fun P : Aᵒᵖ ⥤ Type v => IsLucid P)

/-- A colimit weight is a presheaf on the indexing category of a diagram. -/
structure Weight : Type (max (u + 1) (v + 1)) where
  Shape : Type u
  category : Category.{v} Shape
  functor : letI := category; Shapeᵒᵖ ⥤ Type v

/-- Any collection of weights of the specified sizes, with no small-index condition. -/
abbrev WeightClass := Set (Weight.{v, u})

/-- Existence of the weighted colimit, computed over the elements of the weight. -/
def HasWeightedColimitsOfClass {C : Type*} [Category* C] (Φ : WeightClass.{v, u}) : Prop :=
  ∀ (W : Weight.{v, u}), W ∈ Φ →
    letI := W.category
    ∀ F : W.Shape ⥤ C, HasColimit ((CategoryOfElements.π W.functor).leftOp ⋙ F)

/-- The full subcategory of functors preserving the specified weighted colimits. -/
def PreservesClass {C D : Type*} [Category* C] [Category* D] (Φ : WeightClass.{v, u}) :
    ObjectProperty (C ⥤ D) := fun F ↦
  ∀ (W : Weight.{v, u}), W ∈ Φ →
    letI := W.category
    ∀ G : W.Shape ⥤ C, PreservesColimit ((CategoryOfElements.π W.functor).leftOp ⋙ G) F

/-- Restriction of colimit-preserving functors along the unit. -/
def restrict {C A D : Type*} [Category* C] [Category* A] [Category* D]
    (Φ : WeightClass.{v, u}) (L : A ⥤ C) :
    (PreservesClass (C := C) (D := D) Φ).FullSubcategory ⥤ (A ⥤ D) :=
  (PreservesClass (C := C) (D := D) Φ).ι ⋙ (Functor.whiskeringLeft A C D).obj L

/-- The target has the indicated colimits and restriction along the unit is an
 equivalence of functor categories for every target with these colimits. -/
def IsFreeCocompletion {C : Type*} [Category* C] (Φ : WeightClass.{v, u})
    {A : Type*} [Category* A] (L : A ⥤ C) : Prop :=
  HasWeightedColimitsOfClass (C := C) Φ ∧
    ∀ {D : Type*} [Category* D], HasWeightedColimitsOfClass (C := D) Φ →
      (restrict (D := D) Φ L).IsEquivalence

/-- Does the assignment sending a locally small category to its lucid presheaves
exhibit a free cocompletion for some class of weights? The shape and value universes
for the weights are independent parameters. The allowed targets include sets large
enough to admit all such colimits. -/
theorem main :
    ∃ (Φ : WeightClass.{v, u}),
      ∀ (A : Type 1) [Category.{0} A],
        ∃ L : A ⥤ LucidPresheaf A,
          IsFreeCocompletion.{v, u, 1, 1, 0, 1, (max 1 (max u v)) + 1, max 1 (max u v)} Φ L := by
  sorry

end OMA.S_mo_509689
