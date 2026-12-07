import Mathlib

/-!
# Generating triangulated subcategory

Source: https://mathoverflow.net/questions/490367

Let `A` be an abelian category and let `B` be a weak Serre subcategory of `A`. For a symbol
`* ∈ {b, -}`, let `D^*_B(A)` be the full subcategory of the derived category `D^*(A)` of objects
with cohomology in `B`. Does `D^b_B(A)` generate `D^-_B(A)` in the sense that for every nonzero
object `K ∈ D^-_B(A)`, there is an object `X ∈ D^b_B(A)` and a nonzero morphism `X → K`?
-/

namespace OMA.S_mo_490367

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u

noncomputable section

local instance (A : Type (u + 1)) [Category.{u} A] [Abelian A] :
    HasDerivedCategory A :=
  HasDerivedCategory.standard A

/-- A strictly full subcategory `B` of an abelian category `A` is a weak Serre subcategory
(Stacks Project, Tag 02MO) if it is nonempty (contains a zero object), closed under isomorphisms,
and satisfies the five-term exactness condition: for every exact sequence
`X₀ → X₁ → X₂ → X₃ → X₄` in `A` with `X₀, X₁, X₃, X₄ ∈ B`, one also has `X₂ ∈ B`. -/
def IsWeakSerreSubcategory {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  B.ContainsZero ∧
    B.IsClosedUnderIsomorphisms ∧
    ∀ ⦃X₀ X₁ X₂ X₃ X₄ : A⦄
      (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄)
      (h₀₁ : f₀ ≫ f₁ = 0) (h₁₂ : f₁ ≫ f₂ = 0) (h₂₃ : f₂ ≫ f₃ = 0),
      (ShortComplex.mk f₀ f₁ h₀₁).Exact →
      (ShortComplex.mk f₁ f₂ h₁₂).Exact →
      (ShortComplex.mk f₂ f₃ h₂₃).Exact →
      B X₀ → B X₁ → B X₃ → B X₄ → B X₂

/-- The full subcategory `D^-_B(A)` of the bounded-above derived category `D^-(A)` consisting
of objects whose cohomology in every degree lies in `B`. -/
def minusWithCohomology {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    (B : ObjectProperty A) : ObjectProperty (DerivedCategory.Minus A) :=
  fun K => ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj K.obj)

/-- The full subcategory `D^b_B(A)` of the bounded derived category `D^b(A)` consisting
of objects whose cohomology in every degree lies in `B`. -/
def boundedWithCohomology {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    (B : ObjectProperty A) : ObjectProperty (DerivedCategory.Bounded A) :=
  fun X => ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj X.obj)

/-- The canonical full inclusion functor `D^b(A) ⥤ D^-(A)`. -/
def boundedToMinus (A : Type (u + 1)) [Category.{u} A] [Abelian A] :
    DerivedCategory.Bounded A ⥤ DerivedCategory.Minus A :=
  ObjectProperty.ιOfLE (fun _ hX => hX.2)

/-- MathOverflow 490367: For every abelian category `A`, every weak Serre subcategory `B` of `A`,
and every nonzero object `K ∈ D^-_B(A)`, there exist an object `X ∈ D^b_B(A)` and a nonzero
morphism `X → K` in `D^-(A)`. -/
theorem main :
    ∀ (A : Type (u + 1)) [Category.{u} A] [Abelian A]
      (B : ObjectProperty A),
      IsWeakSerreSubcategory B →
      ∀ K : (minusWithCohomology B).FullSubcategory,
        ¬ IsZero K.obj →
        ∃ (X : (boundedWithCohomology B).FullSubcategory)
          (f : (boundedToMinus A).obj X.obj ⟶ K.obj),
          f ≠ 0 := by
  sorry

end

end OMA.S_mo_490367
