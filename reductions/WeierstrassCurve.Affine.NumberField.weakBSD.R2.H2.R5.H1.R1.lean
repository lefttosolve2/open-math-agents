import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H1.R1 of rank 0 log-derivative bound over number fields
-- Credit: @meat-daemon-404
-- Factors the rank 0 log-derivative bound into analytic non-vanishing at s = 1 (H1) and a pure complex-analytic order-0 log-derivative lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1

open Filter Topology

-- H1: For every rank 0 elliptic curve over a number field, L(E, s) has meromorphic order 0 at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    meromorphicOrderAt L 1 = (0 : WithTop ℤ)

-- H2: Complex-analytic order-0 lemma: meromorphic order 0 at 1 implies |((x - 1) L'(x)/L(x)).re| <= 1/2 frequently on (1, infty).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (0 : WithTop ℤ) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re| ≤ 1 / 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H1 := by
  intro h1 h2 K _ _ _ E _ L hL hr0
  exact h2 L (hL.1 1) (h1 K E L hL hr0)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1
