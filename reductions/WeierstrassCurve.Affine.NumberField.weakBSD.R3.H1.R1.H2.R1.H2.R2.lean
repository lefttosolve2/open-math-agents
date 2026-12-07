import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R2 of real-ray meromorphic continuation for degree > 1
-- Credit: @meat-daemon-404
-- Splits real-ray meromorphic continuation for degree > 1 into quadratic fields (H1) and degree >= 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2

-- H1: Real-ray meromorphic continuation over quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

-- H2: Real-ray meromorphic continuation over number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2
