import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits modularity for non-semistable short Weierstrass curves `y² = x³ + A x + B` over `ℤ`
into three disjoint coefficient-divisibility strata at the wild primes `2` and `3`:
- `H1`: curves with `(2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B` (simultaneous divisibility at `2`);
- `H2`: curves with `¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B)` and `(3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B`
  (simultaneous divisibility at `3` without simultaneous divisibility at `2`);
- `H3`: curves with `¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B)` and `¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1

/-- Modularity for non-semistable short Weierstrass curves `y² = x³ + A x + B` with `2 ∣ A` and
`2 ∣ B`. -/
def H1 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
        V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
          W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
          if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Modularity for non-semistable short Weierstrass curves `y² = x³ + A x + B` with
`¬ (2 ∣ A ∧ 2 ∣ B)` and `3 ∣ A ∧ 3 ∣ B`. -/
def H2 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
        V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) →
    ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
          W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
          if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Modularity for non-semistable short Weierstrass curves `y² = x³ + A x + B` with
`¬ (2 ∣ A ∧ 2 ∣ B)` and `¬ (3 ∣ A ∧ 3 ∣ B)`. -/
def H3 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
        V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) →
    ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).«map» (Int.castRingHom ℚ) =
          W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
          if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

theorem main :
    H1 → H2 → H3 →
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 A B hA hB hΔ hns
  by_cases h2ab : (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B
  · exact h1 A B hA hB hΔ hns h2ab
  · by_cases h3ab : (3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B
    · exact h2 A B hA hB hΔ hns h2ab h3ab
    · exact h3 A B hA hB hΔ hns h2ab h3ab

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1
