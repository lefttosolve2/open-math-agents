import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the local reflection law for the gamma-completed Hasse–Weil L-function
of `E/K` along the standard potential-automorphy trichotomy of the base number
field `K`:
- `H1`: totally real number fields (`IsTotallyReal K`), where potential modularity
  supplies the functional equation;
- `H2`: CM number fields (`IsCMField K`), where potential automorphy over CM fields
  supplies the functional equation;
- `H3`: general number fields that are neither totally real nor CM.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R4

open Filter Set NumberField
open scoped Topology

/-- Local reflection law for the gamma-completed Hasse–Weil L-function over totally real fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsTotallyReal K →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

/-- Local reflection law for the gamma-completed Hasse–Weil L-function over CM fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsCMField K →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

/-- Local reflection law for the gamma-completed Hasse–Weil L-function over non-totally-real, non-CM fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
      (∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  classical
  by_cases hR : IsTotallyReal K
  · exact h1 K E hR
  · by_cases hC : IsCMField K
    · exact h2 K E hC
    · exact h3 K E hR hC

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R4
