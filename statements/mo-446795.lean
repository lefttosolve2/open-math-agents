import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# About an argument in absolute prismatic cohomology

Source: https://mathoverflow.net/questions/446795

Let `A` be a commutative ring and let `I, J` be finitely generated ideals of `A`. If an object `M`
of the unbounded derived category `D(A)` is derived `(I + J)`-complete (in the sense of Stacks
Project Tag 091N, vanishing of morphisms from `Localization.Away f` into all shifts of `M` for
every `f ∈ I + J`), is the derived base change `M ⊗_A^L (A ⧸ I)` in `D(A ⧸ I)` (computed via a
K-projective resolution of `M`) automatically derived `J`-complete?
-/

open CategoryTheory

namespace OMA.S_mo_446795

/-- An object `X` of the unbounded derived category `D(R)` is derived `K`-complete if every
morphism from `Localization.Away f` (placed in degree `0`) to every shift `X⟦n⟧` vanishes for all
`f ∈ K` (Stacks Project Tag 091N). -/
def IsDerivedComplete (R : Type) [CommRing R] [HasDerivedCategory.{1} (ModuleCat R)]
    (K : Ideal R) (X : DerivedCategory (ModuleCat R)) : Prop :=
  ∀ f ∈ K, ∀ (n : ℤ)
    (φ : (DerivedCategory.singleFunctor (ModuleCat R) 0).obj
      (ModuleCat.of R (Localization.Away f)) ⟶ X⟦n⟧),
    φ = 0

/-- The derived base change `P ⊗_A (A ⧸ I)` in `D(A ⧸ I)` of a K-projective cochain complex `P`
of `A`-modules along the quotient map `A →+* A ⧸ I`. -/
noncomputable def derivedQuotientBaseChange {A : Type} [CommRing A] (I : Ideal A)
    [HasDerivedCategory.{1} (ModuleCat (A ⧸ I))] (P : CochainComplex (ModuleCat A) ℤ) :
    DerivedCategory (ModuleCat (A ⧸ I)) :=
  DerivedCategory.Q.obj
    (((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P)

theorem main :
    ∀ (A : Type) [CommRing A] [HasDerivedCategory.{1} (ModuleCat A)]
      (I J : Ideal A) [HasDerivedCategory.{1} (ModuleCat (A ⧸ I))],
      I.FG → J.FG →
      ∀ (M : DerivedCategory (ModuleCat A)),
        IsDerivedComplete A (I + J) M →
        ∀ (P : CochainComplex (ModuleCat A) ℤ),
          P.IsKProjective →
          Nonempty (DerivedCategory.Q.obj P ≅ M) →
          IsDerivedComplete (A ⧸ I) (Ideal.map (Ideal.Quotient.mk I) J)
            (derivedQuotientBaseChange I P) := by
  sorry

end OMA.S_mo_446795
