import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Normalize the positive scale parameter c to unit scale via the exact
logarithmic translation t ↦ t + log c, and split unit-scale integrability into
the large-argument right half-line (t ≥ 0) and the small-argument left half-line
(t ≤ 0). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R2

open MeasureTheory Set
open scoped BigOperators

/-- Continuity of the logarithmic theta profile at unit scale c = 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    Continuous (g 1)

/-- Large-argument integrability of the unit-scale logarithmic theta profile on [0, ∞). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    IntegrableOn (g 1) (Set.Ici 0)

/-- Small-argument integrability of the unit-scale logarithmic theta profile on (-∞, 0]. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    IntegrableOn (g 1) (Set.Iic 0)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H1 := by
  intro hcont hright hleft K _ _ _ E _ d W g c hc
  have h1c : Continuous (g 1) := hcont K E
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
    ext t
    simp [le_total]
  have h1i : Integrable (g 1) := by
    rw [← integrableOn_univ, ← huniv, integrableOn_union]
    exact ⟨hleft K E, hright K E⟩
  have he : g c = fun t : ℝ ↦ ((c : ℂ)⁻¹) * g 1 (t + Real.«log» c) := by
    funext t
    change (Real.«exp» t : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ) =
      ((c : ℂ)⁻¹) * ((Real.«exp» (t + Real.«log» c) : ℂ) *
        ∑' n : ℕ, (E.LFunction n : ℂ) * (W (1 * n * Real.«exp» (t + Real.«log» c)) : ℂ))
    rw [Real.«exp_add», Real.«exp_log» hc, Complex.«ofReal_mul»]
    have hsum :
        (∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)) =
        (∑' n : ℕ, (E.LFunction n : ℂ) * (W (1 * n * (Real.«exp» t * c)) : ℂ)) := by
      apply tsum_congr
      intro n
      congr 2
      ring
    rw [hsum]
    field_simp [Complex.«ofReal_ne_zero».mpr hc.«ne'»]
  rw [he]
  refine ⟨continuous_const.«mul» (h1c.comp (continuous_id.«add» continuous_const)), ?_⟩
  simpa [add_comm] using (h1i.comp_add_left (Real.«log» c)).const_mul ((c : ℂ)⁻¹)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R2
