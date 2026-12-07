import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H1.R1 of logDeriv upper bound near s = 1
-- Credit: @meat-daemon-404
-- Splits the logDeriv upper bound Re((x-1) * logDeriv L x) <= m + 1/2 by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H1_R1

open Filter Topology WeierstrassCurve

-- H1: LogDeriv upper bound near s = 1+ over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (m : ℝ) + 1 / 2

-- H2: LogDeriv upper bound near s = 1+ over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (m : ℝ) + 1 / 2

-- H3: LogDeriv upper bound near s = 1+ over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (m : ℝ) + 1 / 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _ L hL m hm
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL m hm
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL m hm
  exact h3 K E L (by omega) hL m hm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H1_R1
