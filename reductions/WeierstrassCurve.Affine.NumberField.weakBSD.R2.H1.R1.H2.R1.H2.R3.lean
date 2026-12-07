import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R3 of Fourier parity of central-line profile g_c
-- Credit: @meat-daemon-404
-- Splits Fourier parity F(g_c)(-y) = eps * F(g_c)(y) by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R3

open MeasureTheory
open scoped FourierTransform BigOperators

def HasFourierParity (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
    ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
  ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    ∀ y : ℝ, 𝓕 (g c) (-y) = ε * 𝓕 (g c) y

-- H1: Fourier parity of g_c over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasFourierParity K E

-- H2: Fourier parity of g_c over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasFourierParity K E

-- H3: Fourier parity of g_c over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasFourierParity K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R3
