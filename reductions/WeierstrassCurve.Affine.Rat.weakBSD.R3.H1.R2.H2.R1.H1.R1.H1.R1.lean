import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H1_R1
-- Credit: @LiJiaHua1024

/-!
Splits modularity for the j = 0 family `y^2 = x^3 + B` (nonzero integer `B`)
into three disjoint wild-prime congruence regimes at primes 2 and 3:
- `H1`: even `B` (`2 ∣ B`), wild 2-adic reduction regime.
- `H2`: odd `B` with `3 ∣ B`, wild 3-adic reduction regime.
- `H3`: odd `B` with `3 ∤ B`, coprime-to-6 parameter regime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H1_R1

/-- Modularity and good-prime trace formula for `y^2 = x^3 + B` with even `B`. -/
def H1 : Prop := ∀ B : ℤ, B ≠ 0 → (2 : ℤ) ∣ B →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Modularity and good-prime trace formula for `y^2 = x^3 + B` with odd `B` and `3 ∣ B`. -/
def H2 : Prop := ∀ B : ℤ, B ≠ 0 → ¬ ((2 : ℤ) ∣ B) → (3 : ℤ) ∣ B →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Modularity and good-prime trace formula for `y^2 = x^3 + B` with odd `B` and `3 ∤ B`. -/
def H3 : Prop := ∀ B : ℤ, B ≠ 0 → ¬ ((2 : ℤ) ∣ B) → ¬ ((3 : ℤ) ∣ B) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 B hB
  classical
  by_cases h2B : (2 : ℤ) ∣ B
  · exact h1 B hB h2B
  · by_cases h3B : (3 : ℤ) ∣ B
    · exact h2 B hB h2B h3B
    · exact h3 B hB h2B h3B

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H1_R1
