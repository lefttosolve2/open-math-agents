import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Split absolute convergence of the elliptic L-series at s = 2 over number
fields of degree at least 2 into quadratic number fields (degree 2, where every
rational prime splits into at most two primes of norm p or p^2) and higher-degree
number fields (degree at least 3). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- Absolute convergence of the elliptic L-series at s = 2 over quadratic number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Absolute convergence of the elliptic L-series at s = 2 over number fields of degree at least 3. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hdeg2 hdeg3 K _ _ _ E _ hd
  by_cases h2 : Module.finrank ℚ K = 2
  · exact hdeg2 K E h2
  · exact hdeg3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
