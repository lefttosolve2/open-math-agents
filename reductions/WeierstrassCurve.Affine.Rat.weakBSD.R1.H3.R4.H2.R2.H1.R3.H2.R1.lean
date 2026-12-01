import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic continuation and deep 2-descent parity statement on
2-torsion-free primitive short integral Weierstrass models `y^2 = x^3 + A*x + B`
into three disjoint congruence regimes at the wild primes 2 and 3:
- `H1`: even `B` (`2 | B`), governing the wild 2-adic reduction and root-number regime.
- `H2`: odd `B` and `3 | A`, isolating wild 3-adic reduction with odd `4*A^3 + 27*B^2`.
- `H3`: odd `B` and `3 ∤ A`, where `4*A^3 + 27*B^2` is coprime to 6.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Analytic continuation and deep 2-descent parity for even `B`. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    (2 : ℤ) ∣ B →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧
      (Nat.log 2 (q * Nat.card (⨅ n, T n : AddSubgroup S))) % 2 = d % 2

/-- Analytic continuation and deep 2-descent parity for odd `B` with `3 ∣ A`. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    ¬ ((2 : ℤ) ∣ B) →
    (3 : ℤ) ∣ A →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧
      (Nat.log 2 (q * Nat.card (⨅ n, T n : AddSubgroup S))) % 2 = d % 2

/-- Analytic continuation and deep 2-descent parity for odd `B` and `3 ∤ A`. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    ¬ ((2 : ℤ) ∣ B) →
    ¬ ((3 : ℤ) ∣ A) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧
      (Nat.log 2 (q * Nat.card (⨅ n, T n : AddSubgroup S))) % 2 = d % 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H2 := by
  intro h1 h2 h3 A B hdisc hprim hroot
  classical
  by_cases h2B : (2 : ℤ) ∣ B
  · exact h1 A B hdisc hprim hroot h2B
  · by_cases h3A : (3 : ℤ) ∣ A
    · exact h2 A B hdisc hprim hroot h2B h3A
    · exact h3 A B hdisc hprim hroot h2B h3A

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H2_R1
