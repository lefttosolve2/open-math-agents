import Mathlib

/-!
# Definition of a dual pairing of Hopf `*-`algebras

Source: https://mathoverflow.net/questions/509182

Let `A` and `B` be complex Hopf `*-`algebras. A dual pairing of `A` and `B` is a `ℂ`-bilinear form
`⟨·, ·⟩ : A × B → ℂ` pairing multiplication with comultiplication and unit with counit on both
sides (from which antipode adjointness `⟨S(a), b⟩ = ⟨a, S(b)⟩` follows automatically), satisfying
the standard `*-`compatibility identity
`⟨a*, b⟩ = conj ⟨a, S(b)*⟩`
(from which the symmetric identity `⟨a, b*⟩ = conj ⟨S(a)*, b⟩` also follows automatically).

The question asks whether one may instead impose the alternative `S²`-twisted compatibility
condition
`⟨a*, b⟩ = conj ⟨a, S(b*)⟩`,
specifically noting that while `S(b*) = S²(S(b)*)` and both conditions coincide whenever `S² = id`,
it is unclear whether the existence of a (nondegenerate) dual pairing satisfying the first
condition implies the existence of a (nondegenerate) dual pairing between `A` and `B` satisfying
the second condition. (Nondegeneracy is standard and essential, since the trivial counit pairing
`⟨a, b⟩ = ε(a) ε(b)` always satisfies both conditions.)

`main` states the affirmative answer across all complex Hopf `*-`algebras; a disproof exhibits two
complex Hopf `*-`algebras (with `S² ≠ id`) admitting a nondegenerate standard dual pairing but no
nondegenerate dual pairing satisfying `⟨a*, b⟩ = conj ⟨a, S(b*)⟩`.
-/

-- Credit: @shubhamphal

open scoped TensorProduct

namespace OMA.S_mo_509182

universe u v

/-- The conjugate-linear `*-`map on a complex `*-`module `A`, viewed as a `starRingEnd ℂ`-semilinear
endomorphism so it can be tensored with itself via `TensorProduct.map`. -/
def starSemilinear (A : Type u) [AddCommMonoid A] [Module ℂ A] [StarAddMonoid A]
    [StarModule ℂ A] : A →ₗ⋆[ℂ] A where
  toFun := star
  map_add' := star_add
  map_smul' := star_smul

/-- A complex Hopf algebra equipped with a conjugate-linear `*-`ring involution is a
Hopf `*-`algebra if its comultiplication and counit are `*-`preserving. (The antipode identity
`S(S(a)*)* = a` follows automatically by uniqueness of the antipode.) -/
structure IsHopfStarAlgebra (A : Type u) [Ring A] [HopfAlgebra ℂ A]
    [StarRing A] [StarModule ℂ A] : Prop where
  comul_star : ∀ a : A, Coalgebra.comul (R := ℂ) (star a) =
    TensorProduct.map (starSemilinear A) (starSemilinear A) (Coalgebra.comul (R := ℂ) a)
  counit_star : ∀ a : A, Coalgebra.counit (R := ℂ) (star a) =
    star (Coalgebra.counit (R := ℂ) a)

/-- A `ℂ`-bilinear form `P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ` is a dual pairing of complex Hopf algebras if
multiplication and unit on each factor are adjoint to comultiplication and counit on the other. -/
structure IsDualPairing {A : Type u} {B : Type v} [Ring A] [HopfAlgebra ℂ A]
    [Ring B] [HopfAlgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop where
  mul_left : ∀ (a₁ a₂ : A) (b : B), P (a₁ * a₂) b =
    LinearMap.mul' ℂ ℂ (TensorProduct.map (P a₁) (P a₂) (Coalgebra.comul (R := ℂ) b))
  one_left : ∀ b : B, P 1 b = Coalgebra.counit (R := ℂ) b
  mul_right : ∀ (a : A) (b₁ b₂ : B), P a (b₁ * b₂) =
    LinearMap.mul' ℂ ℂ (TensorProduct.map (P.flip b₁) (P.flip b₂) (Coalgebra.comul (R := ℂ) a))
  one_right : ∀ a : A, P a 1 = Coalgebra.counit (R := ℂ) a

/-- A `ℂ`-bilinear pairing `P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ` is nondegenerate if both its left and right
radicals are trivial. -/
def IsNondegenerate {A : Type u} {B : Type v} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop :=
  (∀ a : A, (∀ b : B, P a b = 0) → a = 0) ∧
  (∀ b : B, (∀ a : A, P a b = 0) → b = 0)

/-- The standard Hopf `*-`algebra dual pairing compatibility `⟨a*, b⟩ = conj ⟨a, S(b)*⟩`. -/
def IsStandardStarPairing {A : Type u} {B : Type v} [Ring A] [HopfAlgebra ℂ A] [StarRing A]
    [Ring B] [HopfAlgebra ℂ B] [StarRing B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop :=
  ∀ (a : A) (b : B),
    P (star a) b = star (P a (star (HopfAlgebra.antipode (R := ℂ) b)))

/-- The alternative Hopf `*-`algebra dual pairing compatibility `⟨a*, b⟩ = conj ⟨a, S(b*)⟩`. -/
def IsAltStarPairing {A : Type u} {B : Type v} [Ring A] [HopfAlgebra ℂ A] [StarRing A]
    [Ring B] [HopfAlgebra ℂ B] [StarRing B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop :=
  ∀ (a : A) (b : B),
    P (star a) b = star (P a (HopfAlgebra.antipode (R := ℂ) (star b)))

/-- Whenever two complex Hopf `*-`algebras `A` and `B` possess a nondegenerate dual pairing
satisfying `⟨a*, b⟩ = conj ⟨a, S(b)*⟩`, they also possess a nondegenerate dual pairing satisfying
`⟨a*, b⟩ = conj ⟨a, S(b*)⟩`. -/
theorem main :
    ∀ (A : Type u) (B : Type v) [Ring A] [HopfAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
      [Ring B] [HopfAlgebra ℂ B] [StarRing B] [StarModule ℂ B],
      IsHopfStarAlgebra A → IsHopfStarAlgebra B →
      (∃ P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ,
        IsDualPairing P ∧ IsNondegenerate P ∧ IsStandardStarPairing P) →
      (∃ Q : A →ₗ[ℂ] B →ₗ[ℂ] ℂ,
        IsDualPairing Q ∧ IsNondegenerate Q ∧ IsAltStarPairing Q) := by
  sorry

end OMA.S_mo_509182
