import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits quadratic descent of meromorphic continuation over a non-totally-real, non-CM ground
field `K` by whether `E` has extra automorphisms (`j = 0` or `j = 1728`, where complex
multiplication gives unconditional continuation via Hecke L-functions) or generic
`j`-invariant (`j ≠ 0` and `j ≠ 1728`).
-/

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1

/-- Quadratic descent over a non-totally-real, non-CM ground field `K` for curves with
extra automorphisms (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → Module.finrank K F = 2 →
      (E.«j» = 0 ∨ E.«j» = 1728) →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Quadratic descent over a non-totally-real, non-CM ground field `K` for curves with
generic `j`-invariant (`j ≠ 0` and `j ≠ 1728`). -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → Module.finrank K F = 2 →
      (E.«j» ≠ 0 ∧ E.«j» ≠ 1728) →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ E _ hNR hNC hdeg hE
  by_cases hj : E.«j» = 0 ∨ E.«j» = 1728
  · exact h1 K F E hNR hNC hdeg hj hE
  · exact h2 K F E hNR hNC hdeg ⟨fun h0 => hj (Or.inl h0), fun h1728 => hj (Or.inr h1728)⟩ hE

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1
