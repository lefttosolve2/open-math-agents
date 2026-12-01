import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R3
-- Credit: @LiJiaHua1024
--
-- Splits semistable modularity for integral Weierstrass models W over ℤ into three
-- disjoint local-reduction regimes at the small wild primes 2 and 3 (governing
-- 2-adic and 3-adic modularity lifting and the 3-5 switch):
-- H1: multiplicative reduction at 2 (2 divides the discriminant Δ of W).
-- H2: good reduction at 2 and multiplicative reduction at 3.
-- H3: good reduction at both 2 and 3.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R3

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    (2 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ¬ (2 : ℤ) ∣ W.Δ ∧ (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ¬ (2 : ℤ) ∣ W.Δ ∧ ¬ (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2.H1 := by
  intro h1 h2 h3 W hΔ hss
  classical
  by_cases h2d : (2 : ℤ) ∣ W.Δ
  · exact h1 W hΔ hss h2d
  · by_cases h3d : (3 : ℤ) ∣ W.Δ
    · exact h2 W hΔ hss ⟨h2d, h3d⟩
    · exact h3 W hΔ hss ⟨h2d, h3d⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R3
