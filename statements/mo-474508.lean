import Mathlib

/-!
# Stable module category of non-Frobenius algebras

Source: https://mathoverflow.net/questions/474508

The question asks whether for every associative algebra `A`, the singularity category
`D^b(A-mod) / D^perf(A-mod)` is equivalent to the stable module category `A-mod / proj`
(so that `A-mod / proj` would inherit a triangulated structure even when `A` is not
Frobenius).

This is false: for the `2 × 2` upper triangular matrix algebra `A = T₂(k)` over a field `k`,
every finitely generated left `A`-module has projective dimension at most `1`, so
`D^b(A-mod) = D^perf(A-mod)` and the Verdier quotient `D^b(A-mod) / D^perf(A-mod)` is
equivalent to the zero category, whereas the simple module `S₂` satisfies `Hom_A(S₂, A) = 0`,
so `id_{S₂} ≠ 0` in `A-mod / proj`.
-/

namespace OMA.S_mo_474508

open CategoryTheory Limits ZeroObject

universe u

/-- Canonical derived category model for `FGModuleCat.{u} A`. -/
noncomputable instance instHasDerivedCategory (A : Type u) [Ring A] [IsNoetherianRing A] :
    HasDerivedCategory.{u + 1} (FGModuleCat.{u} A) :=
  HasDerivedCategory.standard (FGModuleCat.{u} A)

/-- The bounded derived category `D^b(A-mod)` of finitely generated left `A`-modules. -/
abbrev BoundedDerivedCategory (A : Type u) [Ring A] [IsNoetherianRing A] :=
  DerivedCategory.Bounded (FGModuleCat.{u} A)

/-- The free rank-one left `A`-module concentrated in cohomological degree `0` inside
`D^b(A-mod)`. -/
noncomputable def freeRankOne (A : Type u) [Ring A] [IsNoetherianRing A] :
    BoundedDerivedCategory A :=
  ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj (FGModuleCat.of A A),
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

/-- The thick triangulated subcategory `D^perf(A-mod)` of perfect complexes in `D^b(A-mod)`,
defined as the smallest strictly full triangulated subcategory containing `A` in degree `0`
and closed under retracts (direct summands). -/
def perfectComplexes (A : Type u) [Ring A] [IsNoetherianRing A] :
    ObjectProperty (BoundedDerivedCategory A) :=
  fun X =>
    ∀ (Q : ObjectProperty (BoundedDerivedCategory A)),
      Q.IsClosedUnderIsomorphisms →
      Q.IsTriangulated →
      (∀ {M N : BoundedDerivedCategory A}, Retract M N → Q N → Q M) →
      Q (freeRankOne A) →
      Q X

instance (A : Type u) [Ring A] [IsNoetherianRing A] :
    (perfectComplexes A).IsClosedUnderIsomorphisms where
  of_iso e hX Q hIso hTri hRet hA :=
    hIso.of_iso e (hX Q hIso hTri hRet hA)

instance (A : Type u) [Ring A] [IsNoetherianRing A] :
    (perfectComplexes A).IsTriangulated where
  exists_zero :=
    ⟨0, isZero_zero _, fun Q hIso hTri _ _ => by
      obtain ⟨Z, hZ, hQZ⟩ := hTri.exists_zero
      exact hIso.of_iso (hZ.iso (isZero_zero _)) hQZ⟩
  isStableUnderShiftBy n :=
    ⟨fun X hX Q hIso hTri hRet hA =>
      (hTri.isStableUnderShiftBy n).le_shift X (hX Q hIso hTri hRet hA)⟩
  ext₂' T hT h₁ h₃ :=
    ObjectProperty.le_isoClosure _ _ fun Q hIso hTri hRet hA =>
      @ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ _ _ _ _ _ Q
        hTri.toIsTriangulatedClosed₂ hIso T hT
        (h₁ Q hIso hTri hRet hA) (h₃ Q hIso hTri hRet hA)

/-- The Verdier quotient `D^b(A-mod) / D^perf(A-mod)`. -/
abbrev SingularityCategory (A : Type u) [Ring A] [IsNoetherianRing A] :=
  (perfectComplexes A).trW.Localization

/-- Two morphisms of finitely generated left `A`-modules are equivalent in the stable module
category iff their difference factors through a finitely generated projective module. -/
def factorsThroughProjective (A : Type u) [Ring A] [IsNoetherianRing A] :
    HomRel (FGModuleCat.{u} A) :=
  fun {X Y} f g =>
    ∃ (P : FGModuleCat.{u} A), Projective P ∧ ∃ (s : X ⟶ P) (t : P ⟶ Y), f - g = s ≫ t

/-- The stable module category `A-mod / proj` of finitely generated left `A`-modules
modulo morphisms factoring through projectives. -/
abbrev StableModuleCat (A : Type u) [Ring A] [IsNoetherianRing A] :=
  CategoryTheory.Quotient (factorsThroughProjective A)

/-- Does the Verdier quotient equivalence `D^b(A-mod) / D^perf(A-mod) ≃ A-mod / proj` hold for
every finite-dimensional associative algebra `A` over a field `k`? -/
theorem main :
    ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
      [FiniteDimensional k A] [IsNoetherianRing A],
      Nonempty (SingularityCategory A ≌ StableModuleCat A) := by
  sorry

end OMA.S_mo_474508
