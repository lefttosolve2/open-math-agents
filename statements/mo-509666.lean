import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Do K-well generated categories exist for any regular K?

Source: https://mathoverflow.net/questions/509666
Asked by Mikhail Bondarko.

For an infinite regular cardinal `K` (formalized by `Cardinal.IsRegular K`, which includes
`ℵ₀ ≤ K`), a triangulated category `T` with all small coproducts is `K`-well generated
in the sense of Neeman (via Krause's characterization: a small shift-closed set `S` of `K`-small
objects that generates `T` and is perfect with respect to small coproducts, conditions G1-G3 of
Krause, Doc. Math. 6 (2001), 121-126).

This file states the existence, for every infinite regular cardinal `K`, of a `K`-well generated
triangulated category that is not `K'`-well generated for any infinite regular cardinal `K' < K`.
-/

namespace OMA.S_mo_509666

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

/-- Canonical morphism from a sub-coproduct over `J : Set I` into the full coproduct `∐ X`. -/
noncomputable def subcoproductInclusion {T : Type v} [Category.{u, v} T] [HasCoproducts.{u} T]
    {I : Type u} (X : I → T) (J : Set I) :
    (∐ fun j : J => X j.1) ⟶ ∐ X :=
  Sigma.desc fun j : J => Sigma.ι X j.1

/-- An object `A` of a category with `u`-small coproducts is `K`-small if every morphism
`A ⟶ ∐ X` into a `u`-small coproduct factors through the sub-coproduct indexed by some subset
`J : Set I` with `Cardinal.mk J < K`. -/
def IsCardinalSmall {T : Type v} [Category.{u, v} T] [HasCoproducts.{u} T]
    (K : Cardinal.{u}) (A : T) : Prop :=
  ∀ (I : Type u) (X : I → T) (g : A ⟶ ∐ X),
    ∃ (J : Set I) (h : A ⟶ ∐ fun j : J => X j.1),
      Cardinal.mk J < K ∧ h ≫ subcoproductInclusion X J = g

/-- A triangulated category `T` with `u`-small coproducts is `K`-well generated if there exists a
`u`-small set `S` of objects of `T`, closed under shifts up to isomorphism, such that:
* (G1) every object `X` with no nonzero morphism from any `A ∈ S` is zero;
* (G2) for every `u`-small family `f i : X i ⟶ Y i`, if postcomposition with `f i` on `A ⟶ -` is
  surjective for all `A ∈ S` and `i : I`, then postcomposition with `Limits.Sigma.map f` on
  `A ⟶ -` is surjective for all `A ∈ S`;
* (G3) every `A ∈ S` is `K`-small. -/
def IsWellGenerated (T : Type v) [Category.{u, v} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    [IsTriangulated T] [HasCoproducts.{u} T] (K : Cardinal.{u}) : Prop :=
  ∃ S : Set T,
    Small.{u} S ∧
    (∀ A ∈ S, ∀ n : ℤ, ∃ B ∈ S, Nonempty (B ≅ A⟦n⟧)) ∧
    (∀ X : T, (∀ A ∈ S, ∀ f : A ⟶ X, f = 0) → IsZero X) ∧
    (∀ (I : Type u) (X Y : I → T) (f : ∀ i : I, X i ⟶ Y i),
      (∀ A ∈ S, ∀ i : I, Function.Surjective fun g : A ⟶ X i => g ≫ f i) →
      ∀ A ∈ S, Function.Surjective fun g : A ⟶ ∐ X => g ≫ Limits.Sigma.map f) ∧
    (∀ A ∈ S, IsCardinalSmall K A)

/-- For every infinite regular cardinal `K`, there exists a `K`-well generated triangulated
category that is not `K'`-well generated for any infinite regular cardinal `K' < K`. -/
theorem main :
    ∀ K : Cardinal.{u}, K.IsRegular →
      ∃ (T : Type (u + 1)) (_ : LargeCategory.{u} T) (_ : HasZeroObject T)
        (_ : HasShift T ℤ) (_ : Preadditive T)
        (_ : ∀ n : ℤ, (shiftFunctor T n).Additive) (_ : Pretriangulated T)
        (_ : IsTriangulated T) (_ : HasCoproducts.{u} T),
        IsWellGenerated T K ∧
        ∀ K' : Cardinal.{u}, K'.IsRegular → K' < K → ¬ IsWellGenerated T K' := by
  sorry

end OMA.S_mo_509666
