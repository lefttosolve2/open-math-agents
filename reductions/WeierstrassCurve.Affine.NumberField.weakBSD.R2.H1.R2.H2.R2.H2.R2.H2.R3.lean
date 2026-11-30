import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the degree ≥ 3 stretched-exponential theta expansion by the
archimedean signature of the base number field `K` into three arithmetic
regimes:
H1: totally real number fields of degree ≥ 3 (where cubic/quartic modularity
    and Taylor potential automorphy apply);
H2: CM number fields of degree ≥ 3 (where the 10-author CM potential
    automorphy theorem applies);
H3: mixed-signature non-CM number fields of degree ≥ 3 (the genuinely open
    frontier outside both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R3

open MeasureTheory Asymptotics Filter NumberField
open scoped Topology

/-- Small-argument stretched-exponential theta expansion over totally real fields of degree ≥ 3. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

/-- Small-argument stretched-exponential theta expansion over CM fields of degree ≥ 3. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

/-- Small-argument stretched-exponential theta expansion over mixed-signature non-CM fields of degree ≥ 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → ¬ IsTotallyReal K → ¬ IsCMField K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ hdeg
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E hdeg
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E hdeg
    · exact hmixed K E hdeg hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R3
