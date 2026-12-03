import Mathlib

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_361417

/-- Canonical `ℂ`-structure morphism `Spec A ⟶ Spec ℂ` for a `ℂ`-algebra `A`. -/
noncomputable def structMor (A : Type) [CommRing A] [Algebra ℂ A] :
    Scheme.Spec.obj (op (CommRingCat.of A)) ⟶ Scheme.Spec.obj (op (CommRingCat.of ℂ)) :=
  Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℂ A)).op

/-- Canonical closed immersion `X_red ⟶ X` from `Spec (A ⧸ nilradical A)` to `Spec A`. -/
noncomputable def canonRed (A : Type) [CommRing A] :
    Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))) ⟶
      Scheme.Spec.obj (op (CommRingCat.of A)) :=
  Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A))).op

/-- Hypotheses on a complex affine scheme `Spec A`: finite type over `ℂ`, Noetherian, irreducible,
positive Krull dimension, generically reduced, containing an embedded point, with regular reduced
quotient `A ⧸ nilradical A`. -/
def IsValidAffineScheme (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  Algebra.FiniteType ℂ A ∧
  IsNoetherianRing A ∧
  IrreducibleSpace (PrimeSpectrum A) ∧
  1 ≤ ringKrullDim A ∧
  (∀ p : PrimeSpectrum A, p.asIdeal ∈ minimalPrimes A → IsReduced (Localization.AtPrime p.asIdeal)) ∧
  (∃ p ∈ associatedPrimes A A, p ∉ minimalPrimes A) ∧
  (∀ q : PrimeSpectrum (A ⧸ nilradical A), IsRegularLocalRing (Localization.AtPrime q.asIdeal))

/-- Part (1): existence of a valid affine complex scheme `X = Spec A` of positive dimension with an
embedded point, non-singular `X_red`, and a `ℂ`-morphism `r : X ⟶ X_red` splitting `canonRed A`.
Part (2): whenever such a splitting `r : X ⟶ X_red` exists, there exists a uniform exponent `k`
and nilpotent ideal sheaves `J U` of `𝒪_X(r⁻¹ U)` (generated on global sections by a nilpotent
ideal of `A`) such that `r_* 𝒪_X(U)` decomposes `𝒪_{X_red}(U)`-linearly as
`𝒪_{X_red}(U) × J U` for every open `U ⊆ X_red`. -/
theorem main :
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A),
      IsValidAffineScheme A ∧
      ∃ (r : Scheme.Spec.obj (op (CommRingCat.of A)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))),
        canonRed A ≫ r = 𝟙 _ ∧
        r ≫ structMor (A ⧸ nilradical A) = structMor A) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A],
      IsValidAffineScheme A →
      ∀ (r : Scheme.Spec.obj (op (CommRingCat.of A)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))),
        canonRed A ≫ r = 𝟙 _ →
        ∃ (k : ℕ)
          (J : ∀ U : (Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))).Opens,
            Ideal Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U)),
          (∀ U, (J U) ^ k = ⊥) ∧
          (∀ U,
            letI : Algebra
              Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U)
              Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U) :=
              (r.app U).hom.toAlgebra
            letI : Module
              Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U)
              (J U) :=
              Module.compHom (J U) (r.app U).hom
            Nonempty
              (Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U) ≃ₗ[
                Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U)]
                Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U) × J U))) := by
  sorry

end OMA.S_mo_361417
