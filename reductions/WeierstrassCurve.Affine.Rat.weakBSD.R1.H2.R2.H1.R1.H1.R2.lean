import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Reduces the existence of a meromorphic continuation of the Hasse-Weil L-function
for elliptic curves `E` over `ℚ` to three disjoint arithmetic regimes determined by
the integrality and 2-divisibility of the denominator of `E.«j»`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), i.e., everywhere potentially good reduction.
- `H2`: non-integral `j`-invariant with even denominator (`E.«j».den ≠ 1` and `2 ∣ E.«j».den`),
  i.e., potentially multiplicative reduction at the prime `2`.
- `H3`: non-integral `j`-invariant with odd denominator (`E.«j».den ≠ 1` and `¬ 2 ∣ E.«j».den`),
  i.e., potentially multiplicative reduction only at odd primes.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H1_R2

/-- Meromorphic continuation of the Hasse-Weil L-function for elliptic curves over `ℚ`
with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Meromorphic continuation of the Hasse-Weil L-function for elliptic curves over `ℚ`
with non-integral `j`-invariant and even denominator (`E.«j».den ≠ 1`, `2 ∣ E.«j».den`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    2 ∣ E.«j».den →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Meromorphic continuation of the Hasse-Weil L-function for elliptic curves over `ℚ`
with non-integral `j`-invariant and odd denominator (`E.«j».den ≠ 1`, `¬ 2 ∣ E.«j».den`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ¬ 2 ∣ E.«j».den →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d
    · exact h3 E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H1_R2
