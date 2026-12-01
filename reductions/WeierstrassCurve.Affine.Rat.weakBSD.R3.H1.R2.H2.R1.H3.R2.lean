import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits modularity for non-semistable short integral Weierstrass models `y ^ 2 = x ^ 3 + A * x + B`
(`A ≠ 0`, `B ≠ 0`, `Δ ≠ 0`) into three disjoint divisibility regimes at the wild primes `2` and `3`:
- `H1`: `(3 : ℤ) ∣ A` (additive or potentially multiplicative bad reduction at `3`);
- `H2`: `¬ ((3 : ℤ) ∣ A)` and `(2 : ℤ) ∣ A` (good or multiplicative at `3` with even `A`, wild at `2`);
- `H3`: `¬ ((3 : ℤ) ∣ A)` and `¬ ((2 : ℤ) ∣ A)` (both `2 ∤ A` and `3 ∤ A`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R2

/-- Modularity for non-semistable short integral models `y ^ 2 = x ^ 3 + A * x + B` with `(3 : ℤ) ∣ A`. -/
def H1 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    (3 : ℤ) ∣ A →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Modularity for non-semistable short integral models with `¬ ((3 : ℤ) ∣ A)` and `(2 : ℤ) ∣ A`. -/
def H2 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((3 : ℤ) ∣ A) →
    (2 : ℤ) ∣ A →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Modularity for non-semistable short integral models with `¬ ((3 : ℤ) ∣ A)` and `¬ ((2 : ℤ) ∣ A)`. -/
def H3 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((3 : ℤ) ∣ A) →
    ¬ ((2 : ℤ) ∣ A) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

theorem main :
    H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 A B hA hB hΔ hns
  classical
  by_cases h3A : (3 : ℤ) ∣ A
  · exact h1 A B hA hB hΔ hns h3A
  · by_cases h2A : (2 : ℤ) ∣ A
    · exact h2 A B hA hB hΔ hns h3A h2A
    · exact h3 A B hA hB hΔ hns h3A h2A

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R2
