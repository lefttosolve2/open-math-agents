import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R2.H2.R1 of positive-rank logDeriv lower bound near s = 1
-- Credit: @meat-daemon-404
-- Splits the positive-rank logDeriv lower bound near s = 1+ into algebraic rank 1 (H1) and higher algebraic rank >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H2_R1

open Filter Topology

-- H1: LogDeriv lower bound near s = 1+ for elliptic curves of algebraic rank 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re

-- H2: LogDeriv lower bound near s = 1+ for elliptic curves of algebraic rank >= 2.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hrne
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · exact h1 K E L hL hr1
  exact h2 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H2_R1
