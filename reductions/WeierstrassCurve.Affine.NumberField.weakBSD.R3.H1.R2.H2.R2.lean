import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Split the Hasse-Weil functional equation over arbitrary number fields by
extension degree [K : Q]:
- H1: degree 1 (K isomorphic to Q, proved by Breuil-Conrad-Diamond-Taylor modularity),
- H2: degree 2 (quadratic number fields, proved by Freitas-Le Hung-Siksek and Caraiani-Newton),
- H3: degree at least 3 (higher-degree number fields).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2

open scoped Topology

/-- Functional equation in degree 1 (rational base field, modularity theorem). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

/-- Functional equation in degree 2 (quadratic number fields). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

/-- Functional equation in degree at least 3 (higher-degree number fields). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E hd2
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2
