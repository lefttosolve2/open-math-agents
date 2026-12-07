import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1 of even-parity conjecture over number fields
-- Credit: @meat-daemon-404
-- Splits the even-parity implication (even analytic order -> even algebraic rank) by field degree: 1 (H1), 2 (H2), >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1

-- H1: Even analytic order forces even algebraic rank over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = 0 → (Module.finrank ℤ E.Point : ℤ) % 2 = 0

-- H2: Even analytic order forces even algebraic rank over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = 0 → (Module.finrank ℤ E.Point : ℤ) % 2 = 0

-- H3: Even analytic order forces even algebraic rank over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = 0 → (Module.finrank ℤ E.Point : ℤ) % 2 = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _ L hL m hm hev
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL m hm hev
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL m hm hev
  exact h3 K E L (by omega) hL m hm hev

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1
