import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split continuity and integrability of the logarithmic theta profile by the
degree `[K : ℚ]` of the base number field into three arithmetic regimes:
- `H1`: degree 1 (`[K : ℚ] = 1`, rational curves, where modularity supplies the
  weight-two cusp form and its Mellin profile).
- `H2`: degree 2 (`[K : ℚ] = 2`, quadratic number fields, where the kernel is
  the 1-dimensional Bessel K0 integral).
- `H3`: higher degree (`3 ≤ [K : ℚ]`, genuinely multi-dimensional Mellin-Barnes
  kernels). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R3

open MeasureTheory
open scoped BigOperators

/-- Continuity and integrability of the logarithmic theta profile over number
fields of degree 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
    ∀ c : ℝ, 0 < c → Continuous (g c) ∧ Integrable (g c)

/-- Continuity and integrability of the logarithmic theta profile over quadratic
number fields (degree 2). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
    ∀ c : ℝ, 0 < c → Continuous (g c) ∧ Integrable (g c)

/-- Continuity and integrability of the logarithmic theta profile over number
fields of degree at least 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
    ∀ c : ℝ, 0 < c → Continuous (g c) ∧ Integrable (g c)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E hd2
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R3
