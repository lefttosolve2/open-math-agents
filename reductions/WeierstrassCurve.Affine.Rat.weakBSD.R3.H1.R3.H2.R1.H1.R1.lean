import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the modularity and Fricke-involution statement for every elliptic curve
`E` over `ℚ` into three disjoint arithmetic regimes according to the denominator
of the `j`-invariant `E.«j».den`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with everywhere
  potentially good reduction (including all rational CM curves and wild potentially
  good reduction at `2` and `3`);
- `H2`: non-integral `j`-invariant with even denominator (`E.«j».den ≠ 1` and
  `2 ∣ E.«j».den`), covering curves with potentially multiplicative reduction at `2`;
- `H3`: non-integral `j`-invariant with odd denominator (`E.«j».den ≠ 1` and
  `¬ 2 ∣ E.«j».den`), covering curves with potentially good reduction at `2` and
  potentially multiplicative reduction at some odd prime dividing `E.«j».den`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1_H1_R1

open Complex Filter Asymptotics Topology UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

/-- Modularity and Fricke involution for elliptic curves over `ℚ` with integral
`j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
        ∀ t : ℝ, 0 < t →
          f (ofComplex (Complex.I * (((1 / ((N : ℝ) * t)) : ℝ) : ℂ))) =
            ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) * f (ofComplex (Complex.I * (t : ℂ)))

/-- Modularity and Fricke involution for elliptic curves over `ℚ` with non-integral
`j`-invariant and even denominator (`E.«j».den ≠ 1` and `2 ∣ E.«j».den`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → 2 ∣ E.«j».den →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
        ∀ t : ℝ, 0 < t →
          f (ofComplex (Complex.I * (((1 / ((N : ℝ) * t)) : ℝ) : ℂ))) =
            ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) * f (ofComplex (Complex.I * (t : ℂ)))

/-- Modularity and Fricke involution for elliptic curves over `ℚ` with non-integral
`j`-invariant and odd denominator (`E.«j».den ≠ 1` and `¬ 2 ∣ E.«j».den`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ¬ 2 ∣ E.«j».den →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
        ∀ t : ℝ, 0 < t →
          f (ofComplex (Complex.I * (((1 / ((N : ℝ) * t)) : ℝ) : ℂ))) =
            ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) * f (ofComplex (Complex.I * (t : ℂ)))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1.H1 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d
    · exact h3 E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1_H1_R1
