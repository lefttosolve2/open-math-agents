import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness and nonnegativity of the central meromorphic order at `s = 1`
into three disjoint arithmetic regimes by `E.«j»`:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`).
- `H2`: everywhere potentially good reduction curves with `E.«j» ∉ {0, 1728}`
  (`E.«j».den = 1`).
- `H3`: curves with potentially multiplicative reduction at some finite prime
  (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H1_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Central meromorphic order is a nonnegative integer for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (E.«j» = 0 ∨ E.«j» = 1728) →
    ∃ d : ℕ, meromorphicOrderAt L 1 = (d : WithTop ℤ)

/-- Central meromorphic order is a nonnegative integer for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j» ≠ 0 →
    E.«j» ≠ 1728 →
    E.«j».den = 1 →
    ∃ d : ℕ, meromorphicOrderAt L 1 = (d : WithTop ℤ)

/-- Central meromorphic order is a nonnegative integer for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den ≠ 1 →
    ∃ d : ℕ, meromorphicOrderAt L 1 = (d : WithTop ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 E _ L hL
  by_cases hj0 : E.«j» = 0
  · exact h1 E L hL (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E L hL (Or.inr hj1728)
    · by_cases hjd : E.«j».den = 1
      · exact h2 E L hL hj0 hj1728 hjd
      · exact h3 E L hL hjd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H1_R2
