import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3
-- Credit: @LiJiaHua1024

/-!
Splits the cofinal 2-descent slope statement for analytic order `d >= 2` on primitive
short integral Weierstrass models without rational 2-torsion into three disjoint
arithmetic regimes by the coefficient `A` and the sign of `4 * A ^ 3 + 27 * B ^ 2`:
- `H1`: `A = 0` (CM curves `y ^ 2 = x ^ 3 + B` with `j = 0`).
- `H2`: `A ≠ 0` and `0 < 4 * A ^ 3 + 27 * B ^ 2` (negative discriminant, one real component).
- `H3`: `A ≠ 0` and `4 * A ^ 3 + 27 * B ^ 2 < 0` (positive discriminant, two real components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R2

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

/-- Cofinal 2-descent slope for `d >= 2` on CM `j = 0` short models `y ^ 2 = x ^ 3 + B`. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A = 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let X := fun (n : ℕ) ↦
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.«log» (X (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.«log» 2))

/-- Cofinal 2-descent slope for `d >= 2` when `A ≠ 0` and `0 < 4 * A ^ 3 + 27 * B ^ 2` (negative discriminant). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A ≠ 0 →
    0 < 4*A^3+27*B^2 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let X := fun (n : ℕ) ↦
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.«log» (X (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.«log» 2))

/-- Cofinal 2-descent slope for `d >= 2` when `A ≠ 0` and `4 * A ^ 3 + 27 * B ^ 2 < 0` (positive discriminant). -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A ≠ 0 →
    4*A^3+27*B^2 < 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let X := fun (n : ℕ) ↦
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.«log» (X (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.«log» 2))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H3 := by
  intro h1 h2 h3 A B hdisc hprim hroot
  by_cases hA : A = 0
  · exact h1 A B hdisc hprim hroot hA
  · rcases lt_or_gt_of_ne hdisc with hlt | hgt
    · exact h3 A B hdisc hprim hroot hA hlt
    · exact h2 A B hdisc hprim hroot hA hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R2
