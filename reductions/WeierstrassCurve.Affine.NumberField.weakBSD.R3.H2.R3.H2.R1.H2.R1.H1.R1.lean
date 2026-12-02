import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits quadratic descent of meromorphic continuation over a totally real ground field `K`
according to the archimedean signature type of the quadratic Galois extension `F / K`:
- `H1`: `F` is totally real (totally real quadratic extension of `K`).
- `H2`: `F` is a CM field (totally imaginary quadratic extension of `K`).
- `H3`: `F` is neither totally real nor CM (mixed-signature quadratic extension of `K`).
-/

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H1_R1

/-- Quadratic descent over a totally real ground field `K` from a totally real quadratic
extension `F`. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    IsTotallyReal K → IsTotallyReal F → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Quadratic descent over a totally real ground field `K` from a CM quadratic
extension `F`. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    IsTotallyReal K → IsCMField F → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Quadratic descent over a totally real ground field `K` from a mixed-signature quadratic
extension `F` that is neither totally real nor CM. -/
def H3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    IsTotallyReal K → ¬ IsTotallyReal F → ¬ IsCMField F → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 K F _ _ _ _ _ _ _ _ _ _ E _ hRK hdeg hE
  by_cases hRF : IsTotallyReal F
  · exact h1 K F E hRK hRF hdeg hE
  · by_cases hCF : IsCMField F
    · exact h2 K F E hRK hCF hdeg hE
    · exact h3 K F E hRK hRF hCF hdeg hE

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H1_R1
