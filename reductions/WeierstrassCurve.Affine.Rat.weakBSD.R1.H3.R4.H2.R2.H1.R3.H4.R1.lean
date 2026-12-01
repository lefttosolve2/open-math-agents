import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H4
-- Credit: @LiJiaHua1024

/-!
Splits the finite-depth 2-descent upper-bound estimate on 2-torsion-free primitive
short integral Weierstrass models `y^2 = x^3 + A*x + B` into three disjoint geometric
regimes by `A = 0` and the sign of the discriminant `Delta = -16*(4*A^3 + 27*B^2)`:
- `H1`: CM `j = 0` Mordell curves (`A = 0`).
- `H2`: non-`j = 0` curves (`A != 0`) with `0 < 4*A^3 + 27*B^2` (negative discriminant, 1 real component).
- `H3`: non-`j = 0` curves (`A != 0`) with `4*A^3 + 27*B^2 < 0` (positive discriminant, 2 real components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H4_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Finite-depth 2-descent upper bound for CM `j = 0` Mordell curves (`A = 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A = 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∃ m : ℕ, q * Nat.card (T m) < 4 * 2^d

/-- Finite-depth 2-descent upper bound for `A ≠ 0` and negative discriminant (`0 < 4*A^3 + 27*B^2`). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A ≠ 0 →
    0 < 4*A^3+27*B^2 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∃ m : ℕ, q * Nat.card (T m) < 4 * 2^d

/-- Finite-depth 2-descent upper bound for `A ≠ 0` and positive discriminant (`4*A^3 + 27*B^2 < 0`). -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    A ≠ 0 →
    4*A^3+27*B^2 < 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∃ m : ℕ, q * Nat.card (T m) < 4 * 2^d

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H4 := by
  intro h1 h2 h3 A B hdisc hprim hroot L d hL hord
  classical
  by_cases hA : A = 0
  · exact h1 A B hdisc hprim hroot hA L d hL hord
  · rcases lt_or_gt_of_ne hdisc with hneg | hpos
    · exact h3 A B hdisc hprim hroot hA hneg L d hL hord
    · exact h2 A B hdisc hprim hroot hA hpos L d hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H4_R1
