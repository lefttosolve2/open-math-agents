import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits existence of a meromorphic continuation of `L(E, s)` with non-negative integral vanishing
order at `s = 1` across the rational 2-torsion dichotomy for `E / Q`:
- `H1`: Curves with a non-trivial rational 2-torsion point (`E(Q)[2] != 0`, reducible mod-2 Galois
  representation).
- `H2`: Curves with trivial rational 2-torsion (`E(Q)[2] = 0`, irreducible cubic 2-division
  polynomial).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H3_R2

open WeierstrassCurve

/-- Meromorphic continuation and non-negative integral order at `s = 1` when `E(Q)` has a non-trivial 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = (a : WithTop ℤ)

/-- Meromorphic continuation and non-negative integral order at `s = 1` when `E(Q)` has trivial 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = (a : WithTop ℤ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1.H3 := by
  intro h2t hno E _
  classical
  by_cases h : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h2t E h
  · exact hno E h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H3_R2
