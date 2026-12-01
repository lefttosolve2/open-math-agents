import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity of non-semistable integral Weierstrass models `W : WeierstrassCurve ℤ`
by divisibility of `(W.Δ, W.c₄)` at the wild primes `2` and `3`, matching the arithmetic
stratification of Conrad-Diamond-Taylor (1999) and Breuil-Conrad-Diamond-Taylor (2001):
- `H1`: simultaneous divisibility `(2 : ℤ) ∣ W.Δ ∧ (2 : ℤ) ∣ W.c₄` (wild/additive regime at `p = 2`).
- `H2`: not in `H1`, with `(3 : ℤ) ∣ W.Δ ∧ (3 : ℤ) ∣ W.c₄` (wild/additive regime at `p = 3`).
- `H3`: neither `2` nor `3` divides both `W.Δ` and `W.c₄` (additive bad reduction only at tame primes `p ≥ 5`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R2

/-- Modularity of non-semistable integral Weierstrass models with `2 ∣ W.Δ` and `2 ∣ W.c₄`. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • W.«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ((2 : ℤ) ∣ W.Δ ∧ (2 : ℤ) ∣ W.c₄) →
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

/-- Modularity of non-semistable integral Weierstrass models not dividing both `Δ` and `c₄` at `2`,
with `3 ∣ W.Δ` and `3 ∣ W.c₄`. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • W.«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((2 : ℤ) ∣ W.Δ ∧ (2 : ℤ) ∣ W.c₄) →
    ((3 : ℤ) ∣ W.Δ ∧ (3 : ℤ) ∣ W.c₄) →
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

/-- Modularity of non-semistable integral Weierstrass models with no simultaneous divisibility
of `Δ` and `c₄` at the wild primes `2` and `3`. -/
def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • W.«map» (Int.castRingHom ℚ) = V.«map» (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ¬ ((2 : ℤ) ∣ W.Δ ∧ (2 : ℤ) ∣ W.c₄) →
    ¬ ((3 : ℤ) ∣ W.Δ ∧ (3 : ℤ) ∣ W.c₄) →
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

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2.H2 := by
  intro h1 h2 h3 W hΔ hns
  classical
  by_cases h2w : (2 : ℤ) ∣ W.Δ ∧ (2 : ℤ) ∣ W.c₄
  · exact h1 W hΔ hns h2w
  · by_cases h3w : (3 : ℤ) ∣ W.Δ ∧ (3 : ℤ) ∣ W.c₄
    · exact h2 W hΔ hns h2w h3w
    · exact h3 W hΔ hns h2w h3w

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R2
