import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity for elliptic curves `E` over `ℚ` into three disjoint arithmetic regimes
following the Wiles / Breuil–Conrad–Diamond–Taylor stratification by rational `2`-torsion and
integrality of the `j`-invariant:
- `H1`: curves with a nontrivial rational `2`-torsion point (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`),
  whose mod-`2` Galois representation is reducible;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at every prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H2_R2

/-- Modularity for elliptic curves over `ℚ` possessing a nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with trivial rational `2`-torsion and integral
`j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with trivial rational `2`-torsion and non-integral
`j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction at primes dividing the
denominator of `E.«j»`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2.H2 := by
  intro h2t hgood hmult E _
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h2t E ht
  · by_cases hj : E.«j».den = 1
    · exact hgood E ht hj
    · exact hmult E ht hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H2_R2
