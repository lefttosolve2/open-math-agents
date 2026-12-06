import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R1 of rank 1 log-derivative bound over number fields
-- Credit: @meat-daemon-404
-- Factors the rank 1 log-derivative bound into simple zero at s = 1 (H1) and a pure complex-analytic order-1 log-derivative residue lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1

open Filter Topology

-- H1: For every rank 1 elliptic curve over a number field, L(E, s) has a simple zero (order 1) at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ)

-- H2: Complex-analytic order-1 lemma: meromorphic order 1 at 1 implies |((x - 1) L'(x)/L(x)).re - 1| <= 1/2 frequently on (1, infty).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - 1| ≤ 1 / 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hr1
  exact h2 L (hL.1 1) (h1 K E L hL hr1)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1
