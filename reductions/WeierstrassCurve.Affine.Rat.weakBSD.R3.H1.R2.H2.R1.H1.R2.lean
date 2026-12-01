import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R2 of step WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1
-- Credit: @LiJiaHua1024

/-! Split modularity of the j = 0 Mordell curves y² = x³ + B (B ∈ ℤ, B ≠ 0)
by divisibility of B at the wild ramification primes 2 and 3 (since
Δ = -432 B² = -2⁴ · 3³ · B²):
H1: 2 ∣ B (even B, higher 2-adic conductor and wild 2-adic ramification);
H2: ¬ (2 ∣ B) ∧ 3 ∣ B (odd B divisible by 3, wild 3-adic ramification);
H3: ¬ (2 ∣ B) ∧ ¬ (3 ∣ B) (B coprime to 6, minimal 2- and 3-adic conductor). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R2

/-- Modularity of j = 0 Mordell curves y² = x³ + B for even nonzero B. -/
def H1 : Prop := ∀ B : ℤ, B ≠ 0 → (2 : ℤ) ∣ B →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Modularity of j = 0 Mordell curves y² = x³ + B for odd nonzero B divisible by 3. -/
def H2 : Prop := ∀ B : ℤ, B ≠ 0 → ¬ (2 : ℤ) ∣ B → (3 : ℤ) ∣ B →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Modularity of j = 0 Mordell curves y² = x³ + B for nonzero B coprime to 6. -/
def H3 : Prop := ∀ B : ℤ, B ≠ 0 → ¬ (2 : ℤ) ∣ B → ¬ (3 : ℤ) ∣ B →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 B hB
  by_cases h2B : (2 : ℤ) ∣ B
  · exact h1 B hB h2B
  · by_cases h3B : (3 : ℤ) ∣ B
    · exact h2 B hB h2B h3B
    · exact h3 B hB h2B h3B

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R2
