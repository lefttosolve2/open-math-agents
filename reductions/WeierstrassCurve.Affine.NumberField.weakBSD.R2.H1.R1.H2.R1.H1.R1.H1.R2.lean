import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Split absolute convergence of the elliptic L-series at s = 2 into its
even-index (2-adic) and odd-index (coprime-to-2) subseries. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R2

/-- Summability of the even-index subseries of the elliptic L-series at s = 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Summable (fun n : ℕ ↦ if n % 2 = 0 then LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) 2 n else 0)

/-- Summability of the odd-index subseries of the elliptic L-series at s = 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Summable (fun n : ℕ ↦ if n % 2 ≠ 0 then LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) 2 n else 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro heven hodd K _ _ _ E _
  refine ((heven K E).add (hodd K E)).congr fun n ↦ ?_
  by_cases hn : n % 2 = 0
  · simp [hn]
  · simp [hn]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R2
