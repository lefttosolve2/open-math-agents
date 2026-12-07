import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H1.R1 of real-valued logDeriv G at s = 1
-- Credit: @meat-daemon-404
-- Splits (logDeriv G 1).im = 0 over number fields by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H1_R1

open Filter Topology WeierstrassCurve

-- H1: (logDeriv G 1).im = 0 over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 →
    (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) → (logDeriv G 1).im = 0

-- H2: (logDeriv G 1).im = 0 over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 2 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 →
    (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) → (logDeriv G 1).im = 0

-- H3: (logDeriv G 1).im = 0 over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    3 ≤ Module.finrank ℚ K →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 →
    (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) → (logDeriv G 1).im = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _ F G n hF hEq hG hG1 hFG
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E F G n hd1 hF hEq hG hG1 hFG
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E F G n hd2 hF hEq hG hG1 hFG
  exact h3 K E F G n (by omega) hF hEq hG hG1 hFG

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H1_R1
