import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the higher-degree entire-regularization criterion for the reflected
logarithmic Dirichlet moments by the archimedean signature of the base number
field `K` into three arithmetic regimes:
H1: totally real number fields of degree at least 2 (accessible via Hilbert
    modular forms and totally real potential automorphy);
H2: CM number fields of degree at least 2 (accessible via the 10-author CM
    potential automorphy theorem);
H3: mixed-signature non-CM number fields of degree at least 2 (the remaining
    open frontier outside both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R2

open NumberField
open scoped NNReal

/-- Entire-regularization moment criterion over totally real number fields of degree > 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.«logMul»^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

/-- Entire-regularization moment criterion over CM number fields of degree > 1. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.«logMul»^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

/-- Entire-regularization moment criterion over mixed-signature non-CM number fields of degree > 1. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → ¬ IsTotallyReal K → ¬ IsCMField K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.«logMul»^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ hdeg
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E hdeg
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E hdeg
    · exact hmixed K E hdeg hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R2
