import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the local functional equation for the 2-Selmer parity of elliptic curves `E / ℚ`
into three disjoint arithmetic regimes by integrality of `E.«j»` and rational 2-torsion:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R2

open Filter WeierstrassCurve
open scoped Topology

/-- 2-Selmer parity functional equation for integral `j`-invariant with rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let r := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z

/-- 2-Selmer parity functional equation for integral `j`-invariant without rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let r := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z

/-- 2-Selmer parity functional equation for non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den ≠ 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let r := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 E _ L hL
  classical
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E L hL hj h2t
    · exact h2 E L hL hj h2t
  · exact h3 E L hL hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R2
