import Mathlib
open CategoryTheory MonoidalCategory

structure TraceStructure (C : Type) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] where
  tr : ∀ {A B : C} (X : C), (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)
  natural : ∀ {A A' B B' : C} (X : C) (f : A' ⟶ A) (g : B ⟶ B') (h : A ⊗ X ⟶ B ⊗ X),
    tr X ((f ▷ X) ≫ h ≫ (g ▷ X)) = f ≫ tr X h ≫ g
  dinatural : ∀ {A B X Y : C} (g : Y ⟶ X) (f : A ⊗ X ⟶ B ⊗ Y),
    tr X (f ≫ (B ◁ g)) = tr Y ((A ◁ g) ≫ f)
  vanishing_unit : ∀ {A B : C} (f : A ⟶ B),
    tr (𝟙_ C) ((ρ_ A).hom ≫ f ≫ (ρ_ B).inv) = f
  vanishing_tensor : ∀ {A B : C} (X Y : C) (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)),
    tr (X ⊗ Y) f = tr X (tr Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  superposing : ∀ {A B D E : C} (X : C) (f : A ⊗ X ⟶ B ⊗ X) (g : D ⟶ E),
    g ⊗ₘ tr X f = tr X ((α_ D A X).hom ≫ (g ⊗ₘ f) ≫ (α_ E B X).inv)
  yanking : ∀ (X : C), tr (A := X) (B := X) X (β_ X X).hom = 𝟙 X

theorem main : ¬ ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C],
    Nonempty (TraceStructure C) := by sorry