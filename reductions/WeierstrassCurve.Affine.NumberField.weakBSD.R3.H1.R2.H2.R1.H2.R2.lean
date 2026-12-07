import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2.R2 of logDeriv symmetry at s = 1 over number fields
-- Credit: @meat-daemon-404
-- Splits local symmetry of deriv (logDeriv G) around s = 1 by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R2

open Filter Topology WeierstrassCurve

-- H1: Local logDeriv symmetry at s = 1 for elliptic curves over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

-- H2: Local logDeriv symmetry at s = 1 for elliptic curves over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 2 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

-- H3: Local logDeriv symmetry at s = 1 for elliptic curves over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    3 ≤ Module.finrank ℚ K →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ F G n hF hEq hG hG1 hFG
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E F G n hd1 hF hEq hG hG1 hFG
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E F G n hd2 hF hEq hG hG1 hFG
  exact h3 K E F G n (by omega) hF hEq hG hG1 hFG

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R2
