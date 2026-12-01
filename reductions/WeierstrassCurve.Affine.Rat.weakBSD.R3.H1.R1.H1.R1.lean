import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.H1 (modularity of elliptic curves over ℚ).
-- Credit: @LiJiaHua1024

/-!
Splits modularity of elliptic curves `E` over `ℚ` into three disjoint arithmetic regimes determined
by the denominator of the `j`-invariant `E.«j».den : ℕ`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering all curves with potentially good
  reduction at every prime (including CM curves and the wild potentially-good cases).
- `H2`: non-integral `j`-invariant with even denominator (`E.«j».den ≠ 1 ∧ 2 ∣ E.«j».den`),
  covering curves with potentially multiplicative reduction at the prime `2`.
- `H3`: non-integral `j`-invariant with odd denominator (`E.«j».den ≠ 1 ∧ ¬ 2 ∣ E.«j».den`),
  covering curves with potentially good reduction at `2` and potentially multiplicative reduction at
  some odd prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H1_R1

/-- Modularity for elliptic curves over `ℚ` with integral `j`-invariant (potentially good reduction
everywhere). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with non-integral `j`-invariant and even denominator
(potentially multiplicative reduction at `2`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → 2 ∣ E.«j».den →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with non-integral `j`-invariant and odd denominator
(potentially multiplicative reduction away from `2`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ¬ 2 ∣ E.«j».den →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1.H1 := by
  classical
  intro h1 h2 h3 E _
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d
    · exact h3 E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H1_R1
