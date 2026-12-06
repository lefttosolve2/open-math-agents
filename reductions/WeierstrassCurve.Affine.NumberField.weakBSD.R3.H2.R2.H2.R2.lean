import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R2 of 2-descent weighted dyadic L-value decay
-- Credit: @meat-daemon-404
-- Splits the weighted dyadic L-value decay inequality by number field degree: degree 1 (Q), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2

open Filter

def HasWeightedDyadicDecay (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) : Prop :=
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  ∃ᶠ n in atTop, (D (n + 1) : ℝ) * ‖L (z (n + 1))‖ ≤ (3 / 2 : ℝ) * (D n : ℝ) * ‖L (z n)‖

-- H1: Weighted dyadic L-value decay for number fields of degree 1 (isomorphic to Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 1 → HasWeightedDyadicDecay K E L

-- H2: Weighted dyadic L-value decay for quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 2 → HasWeightedDyadicDecay K E L

-- H3: Weighted dyadic L-value decay for number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    3 ≤ Module.finrank ℚ K → HasWeightedDyadicDecay K E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hL hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hL hd2
  exact h3 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2
