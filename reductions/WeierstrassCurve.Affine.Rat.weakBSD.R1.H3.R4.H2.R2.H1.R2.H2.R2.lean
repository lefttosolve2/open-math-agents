import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the `d ≤ 1` descent-quotient and uniform `Sha[2 ^ n]` finiteness bound on short integral
models with no rational `2`-torsion into the two exact analytic rank cases:
- `H1`: analytic rank `d = 0` (`L(W, 1) ≠ 0`, Kolyvagin rank-`0` regime where `W(ℚ) / 2 W(ℚ)` is
  trivial of cardinality `2 ^ 0 = 1`);
- `H2`: analytic rank `d = 1` (Gross-Zagier and Kolyvagin rank-`1` regime where a Heegner point
  of infinite order yields `|W(ℚ) / 2 W(ℚ)| = 2 ^ 1 = 2`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H2_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Analytic rank `d = 0` case: `W(ℚ) / 2 W(ℚ)` has cardinality `2 ^ d` and `Sha(W)[2 ^ n]` is
nonempty and uniformly bounded in `n`. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → d = 0 →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) = 2 ^ d ∧
      ∃ C : ℕ, ∀ n : ℕ,
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤ C

/-- Analytic rank `d = 1` case: `W(ℚ) / 2 W(ℚ)` has cardinality `2 ^ d` and `Sha(W)[2 ^ n]` is
nonempty and uniformly bounded in `n`. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → d = 1 →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) = 2 ^ d ∧
      ∃ C : ℕ, ∀ n : ℕ,
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤ C

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H2 := by
  intro h1 h2 A B hdisc hprim hroot W L d hL hord hd
  by_cases hd0 : d = 0
  · exact h1 A B hdisc hprim hroot L d hL hord hd0
  · exact h2 A B hdisc hprim hroot L d hL hord (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H2_R2
