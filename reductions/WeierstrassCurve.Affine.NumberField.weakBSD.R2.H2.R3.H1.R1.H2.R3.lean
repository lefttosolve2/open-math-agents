import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R3 of L(1-t)/L(1+t) sign parity over number fields
-- Credit: @meat-daemon-404
-- Splits the signed ratio positivity 0 < Re((-1)^rank * L(1-t)/L(1+t)) into even rank (positive ratio, H1) and odd rank (negative ratio, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R3

open Filter Topology WeierstrassCurve

-- H1: Even algebraic rank implies Re(L(1 - t) / L(1 + t)) > 0 frequently as t -> 0+.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).re

-- H2: Odd algebraic rank implies Re(L(1 - t) / L(1 + t)) < 0 frequently as t -> 0+.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∃ᶠ t : ℝ in 𝓝[>] 0, (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).re < 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · refine (h1 K E L hL hev).mono fun t ht ↦ ?_
    rw [zpow_natCast, hev.neg_one_pow, one_mul]
    exact ht
  · refine (h2 K E L hL hodd).mono fun t ht ↦ ?_
    rw [zpow_natCast, hodd.neg_one_pow, neg_one_mul, Complex.neg_re]
    linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R3
