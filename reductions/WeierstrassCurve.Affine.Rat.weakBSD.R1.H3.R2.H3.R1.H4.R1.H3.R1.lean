import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the high-rank dyadic Selmer-growth comparison for rational elliptic curves `E` in analytic
rank at least `2` into three disjoint arithmetic classes according to rational `2`-torsion and
integrality of the `j`-invariant `E.«j»`:
- `H1`: curves possessing a nontrivial rational `2`-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where `2`-isogeny descent factors the `2`-primary
  growth;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H3_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
open WeierstrassCurve WeierstrassCurve.Affine

/-- High-rank dyadic growth comparison for rational elliptic curves with a nontrivial rational
`2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → 2 ≤ meromorphicOrderAt L 1 →
      let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∀ k : ℕ, 2 ≤ k → (∀ n, 2 ^ (k + 1) * C n < C (n + 1)) →
        ((k + 1 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- High-rank dyadic growth comparison for rational elliptic curves with trivial rational
`2`-torsion and integral `j`-invariant (everywhere potentially good reduction). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → 2 ≤ meromorphicOrderAt L 1 →
      let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∀ k : ℕ, 2 ≤ k → (∀ n, 2 ^ (k + 1) * C n < C (n + 1)) →
        ((k + 1 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- High-rank dyadic growth comparison for rational elliptic curves with trivial rational
`2`-torsion and non-integral `j`-invariant (potentially multiplicative reduction at some prime). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → 2 ≤ meromorphicOrderAt L 1 →
      let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∀ k : ℕ, 2 ≤ k → (∀ n, 2 ^ (k + 1) * C n < C (n + 1)) →
        ((k + 1 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H3 := by
  intro htor hgood hmult E _
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact htor E h2
  · by_cases hj : E.«j».den = 1
    · exact hgood E h2 hj
    · exact hmult E h2 hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H3_R1
