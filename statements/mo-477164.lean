import Mathlib

/-!
# Splitting in additive categories

Source: https://mathoverflow.net/questions/477164
Credit: @marcusbuffett
-/

namespace OMA.S_mo_477164

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- The specified map identifies the domain with the first summand. -/
def IsSummandInclusion {T : Type*} [Category T] [HasZeroMorphisms T]
    [HasBinaryBiproducts T] {B C : T} (f : B ⟶ C) : Prop :=
  ∃ (D : T) (e : C ≅ B ⊞ D), f ≫ e.hom = biprod.inl

/-- In the additive case the complementary idempotent must split.
In the triangulated case the connecting morphism detects a splitting.
A trace whose composite with the given map is an invertible multiple
of the identity therefore gives the desired direct summand. -/
theorem main :
    (∀ {T : Type*} [Category T] [Preadditive T] [HasBinaryBiproducts T]
      {B C : T} (f : B ⟶ C),
      IsSummandInclusion f ↔
        ∃ (r : C ⟶ B) (D : T) (i : D ⟶ C) (p : C ⟶ D),
          f ≫ r = 𝟙 B ∧ i ≫ p = 𝟙 D ∧ p ≫ i = 𝟙 C - r ≫ f) ∧
    (∀ {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
      [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
      (t : Triangle T), t ∈ distTriang T →
      ((IsSummandInclusion t.mor₁ ↔ t.mor₃ = 0) ∧
        ∀ (n : ℕ) (r : t.obj₂ ⟶ t.obj₁), t.mor₁ ≫ r = n • 𝟙 t.obj₁ →
          IsIso (n • 𝟙 t.obj₁) → IsSummandInclusion t.mor₁)) := by
  sorry

end OMA.S_mo_477164
