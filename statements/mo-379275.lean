import Mathlib

/-!
# 3x3 lemma in triangulated categories

Source: https://mathoverflow.net/questions/379275
Credit: @bufoproover

In a triangulated category, suppose a given 3x3 diagram has exact triangles
in all three columns and in any two of its rows. Must the remaining row
also be an exact triangle? The statement below is the affirmative form of
this question.

Rows and columns are indexed by 0, 1, 2, from top to bottom and from left
to right, respectively. Each row and column has three specified arrows,
the last going from its third object to the shift by 1 of its first
object. The fourth row and fourth column are obtained by shifting the
first row and first column, respectively. Both routes in the lower-right
square end at the twice shifted upper-left object. The eight other squares
commute, and the lower-right square anticommutes.

An exact triangle means a distinguished triangle, with all three of its
specified arrows, including the connecting arrow. The conclusion concerns
the remaining row of the given diagram, without replacing its objects or
arrows. No lift to a diagram of short exact sequences is assumed.
-/

namespace OMA.S_mo_379275

open CategoryTheory CategoryTheory.Pretriangulated

theorem main :
    ∀ (C : Type*) [Category.{_} C] [Preadditive C] [Limits.HasZeroObject C]
      [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
      [Pretriangulated C] [IsTriangulated C],
    let S := shiftFunctor C (1 : ℤ)
    let Δ : Set (Triangle C) := distinguishedTriangles
    ∀ (X : Fin 3 → Fin 3 → C)
      (h₁ : ∀ i, X i 0 ⟶ X i 1)
      (h₂ : ∀ i, X i 1 ⟶ X i 2)
      (h₃ : ∀ i, X i 2 ⟶ S.obj (X i 0))
      (v₁ : ∀ j, X 0 j ⟶ X 1 j)
      (v₂ : ∀ j, X 1 j ⟶ X 2 j)
      (v₃ : ∀ j, X 2 j ⟶ S.obj (X 0 j)),
      (h₁ 0 ≫ v₁ 1 = v₁ 0 ≫ h₁ 1) →
      (h₂ 0 ≫ v₁ 2 = v₁ 1 ≫ h₂ 1) →
      (h₃ 0 ≫ S.map (v₁ 0) = v₁ 2 ≫ h₃ 1) →
      (h₁ 1 ≫ v₂ 1 = v₂ 0 ≫ h₁ 2) →
      (h₂ 1 ≫ v₂ 2 = v₂ 1 ≫ h₂ 2) →
      (h₃ 1 ≫ S.map (v₂ 0) = v₂ 2 ≫ h₃ 2) →
      (h₁ 2 ≫ v₃ 1 = v₃ 0 ≫ S.map (h₁ 0)) →
      (h₂ 2 ≫ v₃ 2 = v₃ 1 ≫ S.map (h₂ 0)) →
      (h₃ 2 ≫ S.map (v₃ 0) = -(v₃ 2 ≫ S.map (h₃ 0))) →
      (∀ j : Fin 3, Δ (Triangle.mk (v₁ j) (v₂ j) (v₃ j))) →
      ∀ i : Fin 3,
        (∀ k : Fin 3, k ≠ i → Δ (Triangle.mk (h₁ k) (h₂ k) (h₃ k))) →
        Δ (Triangle.mk (h₁ i) (h₂ i) (h₃ i)) := by
  sorry

end OMA.S_mo_379275
