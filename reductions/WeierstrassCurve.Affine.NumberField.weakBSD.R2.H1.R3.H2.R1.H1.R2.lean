import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Split Hasse-Weil entire analytic continuation for elliptic curves over number fields
by the extension degree over the rationals:
- H1: degree 1 (rational elliptic curves, proved by Breuil-Conrad-Diamond-Taylor modularity).
- H2: degree 2 (quadratic number fields, where modularity is known over real quadratic fields
  and over broad families of imaginary quadratic fields).
- H3: degree at least 3 (higher-degree number fields, open in general).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R2

/-- Hasse-Weil entire analytic continuation over number fields of degree 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Hasse-Weil entire analytic continuation over quadratic number fields (degree 2). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Hasse-Weil entire analytic continuation over number fields of degree at least 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1.H1 := by
  intro hdeg1 hdeg2 hdeg3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact hdeg1 K E hd1
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact hdeg2 K E hd2
    · exact hdeg3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R2
