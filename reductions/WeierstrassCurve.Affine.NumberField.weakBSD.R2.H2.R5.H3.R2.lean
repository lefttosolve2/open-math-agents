import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H3
-- Credit: @LiJiaHua1024

/-! Split the higher-rank (`rank ≥ 2`) half-unit logarithmic-derivative BSD band
over an arbitrary number field `K` by the archimedean signature of `K` into
three arithmetic regimes:
H1: totally real number fields (`IsTotallyReal K`), where Hilbert modular forms,
    totally real potential automorphy, and real-place base-change methods apply;
H2: CM number fields (`IsCMField K`), where the 10-author CM potential
    automorphy theorem and anticyclotomic Euler-system methods apply;
H3: mixed-signature non-CM number fields (`¬ IsTotallyReal K`, `¬ IsCMField K`),
    the genuinely open frontier outside both totally real and CM potential
    automorphy. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R2

open Filter Topology NumberField

/-- The higher-rank half-unit logarithmic-derivative band over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (Module.finrank ℤ E.Point : ℝ)| ≤ 1 / 2

/-- The higher-rank half-unit logarithmic-derivative band over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (Module.finrank ℤ E.Point : ℝ)| ≤ 1 / 2

/-- The higher-rank half-unit logarithmic-derivative band over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (Module.finrank ℤ E.Point : ℝ)| ≤ 1 / 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H3 := by
  intro hreal hcm hmixed K _ _ _ E _ L hL hr2
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E L hL hr2
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E L hL hr2
    · exact hmixed K E L hL hr2 hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R2
