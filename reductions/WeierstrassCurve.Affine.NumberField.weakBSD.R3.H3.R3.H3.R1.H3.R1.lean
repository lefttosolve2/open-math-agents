import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3.R1 of higher-rank weighted dyadic L-value lower bound
-- Credit: @meat-daemon-404
-- Splits the higher-rank (ord >= 2) weighted dyadic L-value lower bound by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R1

open Filter

def HasHigherRankDyadicBound (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) : Prop :=
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  ∃ᶠ n in atTop, (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖

-- H1: Higher-rank weighted dyadic lower bound over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    HasHigherRankDyadicBound K E L

-- H2: Higher-rank weighted dyadic lower bound over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    HasHigherRankDyadicBound K E L

-- H3: Higher-rank weighted dyadic lower bound over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    HasHigherRankDyadicBound K E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL hord
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL hord
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL hord
  exact h3 K E L (by omega) hL hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R1
