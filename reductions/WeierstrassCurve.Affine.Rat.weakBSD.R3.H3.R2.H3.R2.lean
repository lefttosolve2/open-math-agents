import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier-Kolyvagin rank bound `Module.rank ℤ (E⁄K).Point ≤ 1`
over an imaginary quadratic Heegner field `K = ℚ(√d)` into three arithmetic
regimes by integrality of the `j`-invariant and `ℚ`-rational 2-torsion:
H1: integral `j`-invariant (`E.«j».den = 1`), covering all elliptic curves over
    `ℚ` with potentially good reduction at every finite prime (including all
    CM curves over `ℚ`);
H2: non-integral `j`-invariant (`E.«j».den ≠ 1`, i.«e». potentially multiplicative
    reduction at some finite prime) with a non-trivial `ℚ`-rational 2-torsion
    point (reducible mod-2 Galois representation);
H3: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial `ℚ`-rational
    2-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Heegner-field rank bound for elliptic curves over `ℚ` with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ),
    E.«j».den = 1 →
    d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.«natAbs» * E.«a₁».den * E.«a₂».den * E.«a₃».den * E.«a₄».den * E.«a₆».den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

/-- Heegner-field rank bound for elliptic curves over `ℚ` with non-integral `j`-invariant and a
non-trivial `ℚ`-rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ),
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.«natAbs» * E.«a₁».den * E.«a₂».den * E.«a₃».den * E.«a₄».den * E.«a₆».den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

/-- Heegner-field rank bound for elliptic curves over `ℚ` with non-integral `j`-invariant and
trivial `ℚ`-rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ),
    E.«j».den ≠ 1 →
    (∀ P : E.Point, 2 • P = 0 → P = 0) →
    d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.«natAbs» * E.«a₁».den * E.«a₂».den * E.«a₃».den * E.«a₄».den * E.«a₆».den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H3 := by
  intro hint htor hnotor E _ d L L₁ hd hheeg hL hord hL₁ hord₁ K _ _ _ hK hr
  classical
  by_cases hj : E.«j».den = 1
  · exact hint E d L L₁ hj hd hheeg hL hord hL₁ hord₁ K hK hr
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
    · exact htor E d L L₁ hj ht hd hheeg hL hord hL₁ hord₁ K hK hr
    · refine hnotor E d L L₁ hj ?_ hd hheeg hL hord hL₁ hord₁ K hK hr
      intro P h2P
      by_contra hne
      exact ht ⟨P, hne, h2P⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R2
