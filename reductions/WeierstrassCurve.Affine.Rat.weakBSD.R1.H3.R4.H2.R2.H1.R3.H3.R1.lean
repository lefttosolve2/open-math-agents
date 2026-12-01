import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H3
-- Credit: @LiJiaHua1024

/-!
Splits the arbitrarily deep lower-bound estimate on finite 2-descent multipliers
for 2-torsion-free primitive short integral Weierstrass models by analytic rank `d`:
- `H1`: analytic rank `d = 0` (non-vanishing at `s = 1`).
- `H2`: analytic rank `d = 1` (simple zero at `s = 1`, Gross-Zagier-Kolyvagin regime).
- `H3`: higher analytic rank `2 <= d` (requiring nontrivial rank or deep 2-divisible Sha).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Deep 2-descent lower bound in the analytic rank 0 regime (`d = 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), d = 0 → HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 2^d < 4 * (q * Nat.card (T n))

/-- Deep 2-descent lower bound in the analytic rank 1 regime (`d = 1`). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), d = 1 → HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 2^d < 4 * (q * Nat.card (T n))

/-- Deep 2-descent lower bound in the higher analytic rank regime (`2 ≤ d`). -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), 2 ≤ d → HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 2^d < 4 * (q * Nat.card (T n))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H3 := by
  intro h1 h2 h3 A B hdisc hprim hroot W S q T L d hL hord M
  classical
  by_cases hd0 : d = 0
  · exact h1 A B hdisc hprim hroot L d hd0 hL hord M
  · by_cases hd1 : d = 1
    · exact h2 A B hdisc hprim hroot L d hd1 hL hord M
    · exact h3 A B hdisc hprim hroot L d (by omega) hL hord M

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H3_R1
