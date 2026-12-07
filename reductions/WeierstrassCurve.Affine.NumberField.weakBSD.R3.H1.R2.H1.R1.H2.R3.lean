import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R3 of pole-cancellation for completed L-functions
-- Credit: @meat-daemon-404
-- Splits passing from meromorphic continuation on Re(z) > 1/2 to analytic completed L-function by field degree: 1 (H1), 2 (H2), >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3

open WeierstrassCurve

-- H1: Meromorphic continuation on Re(z) > 1/2 upgrades to analytic completed L-function over degree-1 fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    MeromorphicOn G {z | 1/2 < z.re} → AnalyticOnNhd ℂ G {z | 3/2 < z.re} →
    (∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z) →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

-- H2: Meromorphic continuation on Re(z) > 1/2 upgrades to analytic completed L-function over quadratic fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    MeromorphicOn G {z | 1/2 < z.re} → AnalyticOnNhd ℂ G {z | 3/2 < z.re} →
    (∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z) →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

-- H3: Meromorphic continuation on Re(z) > 1/2 upgrades to analytic completed L-function over fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    MeromorphicOn G {z | 1/2 < z.re} → AnalyticOnNhd ℂ G {z | 3/2 < z.re} →
    (∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z) →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ G hGm hGa hGeq
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E G hd1 hGm hGa hGeq
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E G hd2 hGm hGa hGeq
  exact h3 K E G (by omega) hGm hGa hGeq

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3
