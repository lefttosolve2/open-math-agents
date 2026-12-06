import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H1.R1 of entire Hasse-Weil analytic continuation over number fields
-- Credit: @meat-daemon-404
-- Splits entire analytic continuation of L(E, s) by number field degree: degree 1 (Q, Wiles-BCDT), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

open HasseWeil

-- H1: Entire analytic continuation for elliptic curves over number fields of degree 1 (isomorphic to Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

-- H2: Entire analytic continuation for elliptic curves over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

-- H3: Entire analytic continuation for elliptic curves over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1
