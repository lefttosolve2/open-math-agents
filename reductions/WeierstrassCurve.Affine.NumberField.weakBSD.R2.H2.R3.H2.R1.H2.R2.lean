import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R1.H2.R2 of weighted dyadic L-value lower bound
-- Credit: @meat-daemon-404
-- Splits the weighted dyadic L-value lower bound over number fields into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R2

open Filter

def HasWeightedDyadicBound (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) : Prop :=
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  ∃ᶠ n in atTop, (3 / 8 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖

-- H1: Weighted dyadic L-value lower bound for CM elliptic curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasMeromorphicContinuation E L → HasWeightedDyadicBound K E L

-- H2: Weighted dyadic L-value lower bound for generic elliptic curves outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasMeromorphicContinuation E L → HasWeightedDyadicBound K E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  by_cases hj0 : E.j = 0
  · exact h1 K E L (Or.inl hj0) hL
  by_cases hj1728 : E.j = 1728
  · exact h1 K E L (Or.inr hj1728) hL
  exact h2 K E L hj0 hj1728 hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R2
