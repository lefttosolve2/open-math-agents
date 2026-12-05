import Mathlib

/-! # Mapping cone is a functor
https://mathoverflow.net/questions/442083 -/

namespace OMA.S_mo_442083
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits
universe v₁ v₂ u₁ u₂

theorem main : ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    [IsTriangulated C] [IsTriangulated D]
    (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) (Z : C → D) (i : ∀ A, G.obj A ⟶ Z A)
    (p : ∀ A, Z A ⟶ (shiftFunctor D (1 : ℤ)).obj (F.obj A)),
    (∀ A, Triangle.mk (α.app A) (i A) (p A) ∈ distTriang D) →
    (∀ A B, Subsingleton (Z A ⟶ G.obj B)) →
    ∃ m : ∀ {A B : C}, (A ⟶ B) → (Z A ⟶ Z B),
      (∀ A, m (𝟙 A) = 𝟙 (Z A)) ∧
      (∀ {A B E} (f : A ⟶ B) (g : B ⟶ E), m (f ≫ g) = m f ≫ m g) ∧
      ∀ {A B} (f : A ⟶ B), G.map f ≫ i B = i A ≫ m f ∧
        m f ≫ p B = p A ≫ (shiftFunctor D (1 : ℤ)).map (F.map f) := by sorry
end OMA.S_mo_442083
