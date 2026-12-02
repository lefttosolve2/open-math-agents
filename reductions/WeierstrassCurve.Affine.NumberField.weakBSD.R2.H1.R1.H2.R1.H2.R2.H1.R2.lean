import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the degree-1 time-domain theta reflection identity into elliptic curves
with complex multiplication over the rationals (the thirteen rational CM j-invariants,
accessible via Hecke L-functions) and non-CM elliptic curves over degree-1 number fields. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R2

open MeasureTheory
open scoped BigOperators

/-- Time-domain theta reflection over degree-1 number fields for curves with one of
the thirteen rational CM j-invariants. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    E.«j» ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
      16581375, -884736000, -147197952000, -262537412640768000} : Set K) →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

/-- Time-domain theta reflection over degree-1 number fields for non-CM curves
(outside the thirteen rational CM j-invariants). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
      16581375, -884736000, -147197952000, -262537412640768000} : Set K) →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd
  by_cases hcm : E.«j» ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
      16581375, -884736000, -147197952000, -262537412640768000} : Set K)
  · exact h1 K E hd hcm
  · exact h2 K E hd hcm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R2
