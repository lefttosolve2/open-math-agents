import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H1
-- Credit: @LiJiaHua1024

/-! Separate the right-half-plane absolute-convergence package over degree-one
number fields into three independent analytic components: continuity of the
exponential theta series on (0, infty), its Mellin transform identity on
Re(s) = 3, and quadratic vertical strip decay of the completed L-series on
Re(z) in [3, b]. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H1_R1

open Complex Set

/-- Continuity of the exponential theta series on the positive real axis for
elliptic curves over degree-one number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ)
    ContinuousOn θ (Ioi 0)

/-- Mellin transform identity on the vertical line Re(s) = 3 for the
exponential theta series over degree-one number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ)
    ∀ s : ℂ, s.«re» = 3 → HasMellin θ s (Gamma s * E.LSeries s)

/-- Quadratic vertical decay of the completed L-series on vertical strips
[3, b] for elliptic curves over degree-one number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    ∀ b : ℝ, 3 ≤ b → ∃ C ≥ 0, ∀ z : ℂ, z.«re» ∈ Icc 3 b →
      ‖Gamma z * E.LSeries z‖ * (1 + z.«im» ^ 2) ≤ C

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _ hd
  dsimp only
  exact ⟨h1 K E hd, h2 K E hd, h3 K E hd⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H1_R1
