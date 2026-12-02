import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H1
-- Credit: @LiJiaHua1024

/-! Split continuity of the unscaled elliptic theta profile on the positive real
axis across the overlapping open cover (0, 2) and (1, +inf), separating local
small-argument behavior near zero from uniform large-argument tail convergence. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H1_R1

open MeasureTheory

/-- Continuity of the unscaled theta profile on the bounded open interval (0, 2). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ContinuousOn θ (Set.Ioo 0 2)

/-- Continuity of the unscaled theta profile on the large-argument open ray (1, +inf). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ContinuousOn θ (Set.Ioi 1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  by_cases hx2 : x < 2
  · exact ((h1 K E x ⟨hx0, hx2⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨hx0, hx2⟩)).continuousWithinAt
  · have hx1 : (1 : ℝ) < x := by linarith
    exact ((h2 K E x hx1).continuousAt (isOpen_Ioi.mem_nhds hx1)).continuousWithinAt

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H1_R1
