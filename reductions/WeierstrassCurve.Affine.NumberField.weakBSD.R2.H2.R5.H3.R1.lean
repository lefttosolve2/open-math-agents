import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H3.R1 of higher-rank log-derivative bound over number fields
-- Credit: @meat-daemon-404
-- Factors the rank >= 2 log-derivative bound into meromorphic order equality at s = 1 (H1) and a pure complex-analytic log-derivative residue lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1

open Filter Topology

-- H1: For elliptic curves of algebraic rank >= 2 over number fields, meromorphicOrderAt L 1 equals algebraic rank.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

-- H2: Pure complex-analytic log-derivative residue lemma for meromorphic functions of finite natural order r >= 2 at s = 1.
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ),
    2 ≤ r →
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (r : WithTop ℤ) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1 / 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H3 := by
  intro h1 h2 K _ _ _ E _ L hL hr2
  exact h2 L (Module.finrank ℤ E.Point) hr2 (hL.1 1) (h1 K E L hL hr2)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1
