import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H1_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ¬ (2 : ℤ) ∣ W.Δ → (3 : ℤ) ∣ W.Δ →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ¬ (2 : ℤ) ∣ W.Δ → ¬ (3 : ℤ) ∣ W.Δ →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 W hΔ h2Δ hss
  by_cases h3Δ : (3 : ℤ) ∣ W.Δ
  · exact h1 W hΔ h2Δ h3Δ hss
  · exact h2 W hΔ h2Δ h3Δ hss

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H1_R1
