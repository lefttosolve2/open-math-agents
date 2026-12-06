import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R2 of analytic rank 1 => non-torsion point over number fields
-- Credit: @meat-daemon-404
-- Splits existence of a non-torsion point when ord_{s=1} L(E, s) = 1 by field degree: degree 1 (Gross-Zagier over Q), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R2

-- H1: Analytic rank 1 implies a non-torsion point over number fields of degree 1 (Gross-Zagier over Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

-- H2: Analytic rank 1 implies a non-torsion point over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

-- H3: Analytic rank 1 implies a non-torsion point over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL hord
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL hord
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL hord
  exact h3 K E L (by omega) hL hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R2
