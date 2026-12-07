import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R2.H1.R1 of rank-0 logDeriv lower bound near s = 1
-- Credit: @meat-daemon-404
-- Splits the rank-0 logDeriv lower bound near s = 1+ by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H1_R1

open Filter Topology

-- H1: Rank-0 logDeriv lower bound near s = 1+ over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re

-- H2: Rank-0 logDeriv lower bound near s = 1+ over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re

-- H3: Rank-0 logDeriv lower bound near s = 1+ over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2.H1 := by
  intro h1 h2 h3 K _ _ _ E _ L hL hr0 hnot
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL hr0 hnot
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL hr0 hnot
  exact h3 K E L (by omega) hL hr0 hnot

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H1_R1
