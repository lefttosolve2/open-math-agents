import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity of elliptic curves `E` over `ℚ` into three disjoint arithmetic classes according
to rational `2`-torsion and integrality of the `j`-invariant `E.«j»`:
- `H1`: curves possessing a nontrivial rational `2`-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where the mod-`2` Galois representation is reducible;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having potentially good reduction at every finite prime;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R3

/-- Modularity for elliptic curves over `ℚ` with a nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with trivial rational `2`-torsion and integral
`j`-invariant (everywhere potentially good reduction). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `ℚ` with trivial rational `2`-torsion and non-integral
`j`-invariant (potentially multiplicative reduction at some prime). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H2 := by
  intro htor hgood hmult E _
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact htor E h2
  · by_cases hj : E.«j».den = 1
    · exact hgood E h2 hj
    · exact hmult E h2 hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R3
