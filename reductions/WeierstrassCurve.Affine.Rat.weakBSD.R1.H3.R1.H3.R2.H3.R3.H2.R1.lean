import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the bounded exponent of the 2-primary Tate-Shafarevich group
`E.tateShafarevich` for an elliptic curve `E` over `ℚ` into three arithmetic
regimes by integrality of the `j`-invariant (`E.«j».den = 1`) and existence of
a nontrivial rational 2-torsion point:
H1: curves with integral `j`-invariant (`E.«j».den = 1`, i.e., potentially good
    reduction everywhere);
H2: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) possessing a
    nontrivial rational 2-torsion point (where 2-isogeny descent applies);
H3: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and trivial
    rational 2-torsion (where full 2-descent applies). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3_H2_R1

/-- Bounded exponent of the 2-primary Tate-Shafarevich group for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

/-- Bounded exponent of the 2-primary Tate-Shafarevich group for curves with non-integral `j`-invariant and nontrivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

/-- Bounded exponent of the 2-primary Tate-Shafarevich group for curves with non-integral `j`-invariant and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3.H2 := by
  intro hInt hTors hNoTors E _
  by_cases hj : E.«j».den = 1
  · exact hInt E hj
  · by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact hTors E hj h2
    · exact hNoTors E hj h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3_H2_R1
