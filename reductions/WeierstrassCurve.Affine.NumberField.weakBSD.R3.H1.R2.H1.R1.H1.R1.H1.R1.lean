import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Strengthen meromorphic continuation a positive distance past the critical line
to analytic continuation on the same half-plane, and split the base number field
into degree 1 and degree at least 2. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1_H1_R1

open Set Filter

/-- Analytic continuation of the Hasse-Weil L-series a positive distance past the
critical line for elliptic curves over degree-one number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ (d : ℝ) (G : ℂ → ℂ), 0 < d ∧ AnalyticOnNhd ℂ G {z : ℂ | 1 - d < z.«re»} ∧
      ∀ z : ℂ, (3 / 2 : ℝ) < z.«re» → G z = E.LSeries z

/-- Analytic continuation of the Hasse-Weil L-series a positive distance past the
critical line for elliptic curves over number fields of degree at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ∃ (d : ℝ) (G : ℂ → ℂ), 0 < d ∧ AnalyticOnNhd ℂ G {z : ℂ | 1 - d < z.«re»} ∧
      ∀ z : ℂ, (3 / 2 : ℝ) < z.«re» → G z = E.LSeries z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcont :
      ∃ (d : ℝ) (G : ℂ → ℂ), 0 < d ∧ AnalyticOnNhd ℂ G {z : ℂ | 1 - d < z.«re»} ∧
        ∀ z : ℂ, (3 / 2 : ℝ) < z.«re» → G z = E.LSeries z := by
    by_cases hd : Module.finrank ℚ K = 1
    · exact h1 K E hd
    · exact h2 K E (by omega)
  obtain ⟨d, G, hd, hAn, hEq⟩ := hcont
  refine ⟨d, G, hd, fun z hz => (hAn z hz).meromorphicAt, fun z hz => hAn z ?_, hEq⟩
  change 1 - d < z.«re»
  change (3 / 2 : ℝ) < z.«re» at hz
  linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1_H1_R1
