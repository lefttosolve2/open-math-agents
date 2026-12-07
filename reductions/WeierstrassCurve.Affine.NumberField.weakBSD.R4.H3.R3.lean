import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R3 of one-unit rank window over number fields
-- Credit: @meat-daemon-404
-- Splits the one-unit rank window |ord_{s=1} L(E, s) - rank E(K)| <= 1 by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R3

open WeierstrassCurve

def HasOneUnitRankWindow (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) : Prop :=
  ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧
    (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m ∧
    m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

-- H1: One-unit rank window for elliptic curves over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L → HasOneUnitRankWindow K E L

-- H2: One-unit rank window for elliptic curves over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L → HasOneUnitRankWindow K E L

-- H3: One-unit rank window for elliptic curves over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L → HasOneUnitRankWindow K E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL
  exact h3 K E L (by omega) hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R3
