import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1
-- Credit: @LiJiaHua1024

/-!
Splits the inverse quartic-residue Hecke character construction for the j = 1728
family `y^2 = x^3 + A*x` (nonzero integer `A`) by 2-adic parity and sign:
- `H1`: even `A` (`2 ∣ A`), wild 2-adic conductor regime.
- `H2`: positive odd `A` (`2 ∤ A` and `0 < A`).
- `H3`: negative odd `A` (`2 ∤ A` and `A < 0`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1

/-- Inverse quartic-residue Gaussian theta weight for `y^2 = x^3 + A*x` with even `A`. -/
def H1 : Prop := ∀ A : ℤ, A ≠ 0 → (2 : ℤ) ∣ A →
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ ∃ w : ZMod m → ZMod m → ℂ,
      (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
        w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) ∧
      let N := 4 * m ^ 2
      let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
      let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
        if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
          w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
      b 1 = 1 ∧ (∀ u v : ℕ, u.Coprime v → b (u * v) = b u * b v) ∧
      (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
        b (p ^ (r + 2)) = b p * b (p ^ (r + 1)) - p * b (p ^ r)) ∧
      (∀ p r : ℕ, p.Prime → p ∣ N → b (p ^ (r + 2)) = b p * b (p ^ (r + 1))) ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ N →
        b p = (((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (W.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Inverse quartic-residue Gaussian theta weight for `y^2 = x^3 + A*x` with positive odd `A`. -/
def H2 : Prop := ∀ A : ℤ, A ≠ 0 → ¬ ((2 : ℤ) ∣ A) → 0 < A →
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ ∃ w : ZMod m → ZMod m → ℂ,
      (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
        w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) ∧
      let N := 4 * m ^ 2
      let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
      let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
        if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
          w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
      b 1 = 1 ∧ (∀ u v : ℕ, u.Coprime v → b (u * v) = b u * b v) ∧
      (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
        b (p ^ (r + 2)) = b p * b (p ^ (r + 1)) - p * b (p ^ r)) ∧
      (∀ p r : ℕ, p.Prime → p ∣ N → b (p ^ (r + 2)) = b p * b (p ^ (r + 1))) ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ N →
        b p = (((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (W.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Inverse quartic-residue Gaussian theta weight for `y^2 = x^3 + A*x` with negative odd `A`. -/
def H3 : Prop := ∀ A : ℤ, A ≠ 0 → ¬ ((2 : ℤ) ∣ A) → A < 0 →
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ ∃ w : ZMod m → ZMod m → ℂ,
      (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
        w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) ∧
      let N := 4 * m ^ 2
      let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
      let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
        if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
          w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
      b 1 = 1 ∧ (∀ u v : ℕ, u.Coprime v → b (u * v) = b u * b v) ∧
      (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
        b (p ^ (r + 2)) = b p * b (p ^ (r + 1)) - p * b (p ^ r)) ∧
      (∀ p r : ℕ, p.Prime → p ∣ N → b (p ^ (r + 2)) = b p * b (p ^ (r + 1))) ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ N →
        b p = (((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (W.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 A hA
  classical
  by_cases h2A : (2 : ℤ) ∣ A
  · exact h1 A hA h2A
  · by_cases hpos : 0 < A
    · exact h2 A hA h2A hpos
    · exact h3 A hA h2A (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1
