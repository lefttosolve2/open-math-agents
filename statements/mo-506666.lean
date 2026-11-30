import Mathlib

/-!
# Obstructions to equipping a symmetric monoidal category with a trace structure

Source: https://mathoverflow.net/questions/506666
Status: refuted

Can a trace structure (in the sense of Joyal, Street, and Verity) always be added to
an arbitrary symmetric monoidal category, without assuming additional structure such as
duals or cartesian structure?
-/

namespace OMA.S_mo_506666

open CategoryTheory MonoidalCategory BraidedCategory

structure TraceStructure (C : Type) [Category.{0} C] [MonoidalCategory.{0} C]
    [SymmetricCategory.{0} C] where
  tr : ∀ {X A B : C}, (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)
  tightening : ∀ {X A A' B B' : C} (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B'),
    tr ((g ▷ X) ≫ f ≫ (h ▷ X)) = g ≫ tr f ≫ h
  sliding : ∀ {X Y A B : C} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X),
    tr (f ≫ (B ◁ g)) = tr ((A ◁ g) ≫ f)
  vanishing_unit : ∀ {A B : C} (f : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C),
    tr f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom
  vanishing_tensor : ∀ {X Y A B : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)),
    tr f = tr (tr ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  superposing : ∀ {X A B C' D : C} (f : A ⊗ X ⟶ B ⊗ X) (g : C' ⟶ D),
    g ⊗ₘ tr f = tr ((α_ C' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ D B X).inv)
  yanking : ∀ (X : C), tr (β_ X X).hom = 𝟙 X

theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory.{0} C] [SymmetricCategory.{0} C],
      Nonempty (TraceStructure C) := by
  sorry

end OMA.S_mo_506666
