import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R3 of Mellin transform and tail decay of smoothed theta series
-- Credit: @meat-daemon-404
-- Splits the Mellin transform and rapid decay of the smoothed theta series by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R3

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

def HasSmoothedMellin (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
  ∀ c : ℝ, 0 < c → LocallyIntegrableOn (θ c) (Ioi 0) ∧
    (∀ r : ℝ, θ c =O[atTop] (fun x : ℝ ↦ x ^ r)) ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasMellin (θ c) s
      ((c : ℂ) ^ (-s) * Gamma s ^ d * E.LSeries s)

-- H1: Smoothed theta Mellin transform and rapid decay over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasSmoothedMellin K E

-- H2: Smoothed theta Mellin transform and rapid decay over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasSmoothedMellin K E

-- H3: Smoothed theta Mellin transform and rapid decay over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasSmoothedMellin K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R3
