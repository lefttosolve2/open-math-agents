import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the semistable modularity and Hecke-eigenform existence step for an
integral Weierstrass model `W` over `ℤ` by reduction behavior at the wild primes
`2` and `3` (divisibility of the discriminant `W.Δ` by `2` and `3`):
H1: multiplicative reduction at both `2` and `3` (`(2 : ℤ) ∣ W.Δ` and `(3 : ℤ) ∣ W.Δ`);
H2: multiplicative reduction at `2` and good reduction at `3` (`(2 : ℤ) ∣ W.Δ` and `¬ (3 : ℤ) ∣ W.Δ`);
H3: good reduction at `2` and multiplicative reduction at `3` (`¬ (2 : ℤ) ∣ W.Δ` and `(3 : ℤ) ∣ W.Δ`);
H4: good reduction at both `2` and `3` (`¬ (2 : ℤ) ∣ W.Δ` and `¬ (3 : ℤ) ∣ W.Δ`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H1_R1

/-- Semistable modularity when `W` has bad multiplicative reduction at both `2` and `3`. -/
def H1 : Prop := ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    (2 : ℤ) ∣ W.Δ → (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Semistable modularity when `W` has bad multiplicative reduction at `2` and good reduction at `3`. -/
def H2 : Prop := ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    (2 : ℤ) ∣ W.Δ → ¬ (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Semistable modularity when `W` has good reduction at `2` and bad multiplicative reduction at `3`. -/
def H3 : Prop := ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ¬ (2 : ℤ) ∣ W.Δ → (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

/-- Semistable modularity when `W` has good reduction at both `2` and `3`. -/
def H4 : Prop := ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ¬ (2 : ℤ) ∣ W.Δ → ¬ (3 : ℤ) ∣ W.Δ →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.«map» (Int.castRingHom ℚ) = W'.«map» (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.«map» (Int.castRingHom (ZMod p))).«toAffine».Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 W hd hs
  classical
  by_cases h2d : (2 : ℤ) ∣ W.Δ
  · by_cases h3d : (3 : ℤ) ∣ W.Δ
    · exact h1 W hd hs h2d h3d
    · exact h2 W hd hs h2d h3d
  · by_cases h3d : (3 : ℤ) ∣ W.Δ
    · exact h3 W hd hs h2d h3d
    · exact h4 W hd hs h2d h3d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H1_R1
