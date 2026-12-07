import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3.H1.R1 of abscissaOfAbsConv < 2 over number fields
-- Credit: @meat-daemon-404
-- Stratifies L-series abscissaOfAbsConv < 2 over number fields by field degree: rational (H1), quadratic (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R1

open WeierstrassCurve

-- H1: Abscissa of absolute convergence < 2 for elliptic curves over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1/2 < s.re} →
    (∀ s : ℂ, 3/2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹)^Module.finrank ℚ K = E.LSeries s) →
    (∃ z : ℂ, 1/2 < z.re ∧ F z ≠ 0) →
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < (2 : ℂ).re

-- H2: Abscissa of absolute convergence < 2 for elliptic curves over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    AnalyticOnNhd ℂ F {s | 1/2 < s.re} →
    (∀ s : ℂ, 3/2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹)^Module.finrank ℚ K = E.LSeries s) →
    (∃ z : ℂ, 1/2 < z.re ∧ F z ≠ 0) →
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < (2 : ℂ).re

-- H3: Abscissa of absolute convergence < 2 for elliptic curves over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    AnalyticOnNhd ℂ F {s | 1/2 < s.re} →
    (∀ s : ℂ, 3/2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹)^Module.finrank ℚ K = E.LSeries s) →
    (∃ z : ℂ, 1/2 < z.re ∧ F z ≠ 0) →
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < (2 : ℂ).re

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _ F hF hEq hne
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E F hd1 hF hEq hne
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E F hd2 hF hEq hne
    · exact h3 K E F (by omega) hF hEq hne

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R1
