import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits modularity of elliptic curves over `ℚ` into three disjoint arithmetic
regimes by integrality of the `j`-invariant (`E.«j».den = 1`) and parity of the
denominator `E.«j».den` (detecting potentially multiplicative reduction at the
prime `2`):
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good
  reduction).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with even denominator
  (`2 ∣ E.«j».den`, potentially multiplicative reduction at `p = 2`).
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with odd denominator
  (`¬ 2 ∣ E.«j».den`, potentially good reduction at `p = 2` and potentially
  multiplicative reduction only at odd primes).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H1_R1

/-- Modularity over `ℚ` for curves with integral `j`-invariant (`E.«j».den = 1`,
everywhere potentially good reduction). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity over `ℚ` for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`)
and even denominator (`2 ∣ E.«j».den`, potentially multiplicative reduction at `2`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    2 ∣ E.«j».den →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity over `ℚ` for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`)
and odd denominator (`¬ 2 ∣ E.«j».den`, potentially good reduction at `2`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ¬ (2 ∣ E.«j».den) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 E _
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d
    · exact h3 E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H1_R1
