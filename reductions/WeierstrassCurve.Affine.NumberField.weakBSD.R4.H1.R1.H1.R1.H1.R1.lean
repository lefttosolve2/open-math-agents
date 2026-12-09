import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1.H1.R1 split into j = 0 vs j = 1728
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation for degree-1 CM curves into j = 0 (H1) and j = 1728 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: Equianharmonic CM curves with j = 0 over degree-1 number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j = 0 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

-- H2: Lemniscatic CM curves with j = 1728 over degree-1 number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j = 1728 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hdeg hj
  rcases hj with hj0 | hj1728
  · exact h1 K E hdeg hj0
  · exact h2 K E hdeg hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H1_R1
