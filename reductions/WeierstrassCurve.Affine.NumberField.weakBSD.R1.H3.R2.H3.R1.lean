import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H3
-- Credit: @LiJiaHua1024

/-! Split the equality between analytic rank and the 2-infinity Selmer corank
(Mordell-Weil rank plus F_2-dimension of infinitely 2-divisible 2-torsion in
the Tate-Shafarevich group) over a number field `K` by the archimedean signature
of `K` into three arithmetic regimes:
H1: totally real number fields (where modularity over `ℚ` and real quadratic
    fields, Hilbert modular forms, and totally real potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem and
    anticyclotomic Euler-system methods apply);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1

open NumberField

/-- Analytic rank equals the 2-infinity Selmer corank over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) : ℕ) : WithTop ℤ)

/-- Analytic rank equals the 2-infinity Selmer corank over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) : ℕ) : WithTop ℤ)

/-- Analytic rank equals the 2-infinity Selmer corank over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) : ℕ) : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H3 := by
  intro hreal hcm hmixed K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E
    · exact hmixed K E hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1
