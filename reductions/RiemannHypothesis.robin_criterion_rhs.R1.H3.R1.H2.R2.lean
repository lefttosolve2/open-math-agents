import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1
import Mathlib

/-!
# Global ConvexSlope–Schoenfeld Bridge for Unconditional `RiemannHypothesis.robin_criterion_rhs.R1.H3.R1.H2` (`74,500` Cutoff)
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2

open Real Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m : ℕ, 5040 < m →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    5 ≤ m.primeFactors.card ∧
      ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors

def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → 74500 ≤ Real.log (m : ℝ) →
    ((∑ p ∈ Nat.primesLE ⌊Real.log (m : ℝ)⌋₊,
        (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))))) +
      1 / (⌊Real.log (m : ℝ)⌋₊ : ℝ) + Real.log (m : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))) <
      eulerMascheroniConstant + Real.log (Real.log (Real.log (m : ℝ))) +
        (113 / 50 : ℝ) * ((Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (Real.log (m : ℝ)))⁻¹)) →
    ((113 / 50 : ℝ) * ((Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (Real.log (m : ℝ)))⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊Real.log (m : ℝ) / 2⌋₊,
        min (Real.log (p : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) ((p : ℝ)⁻¹ ^ 2)) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

def H3 : Prop :=
  ∀ m : ℕ, 5040 < m → Real.log (m : ℝ) < 74500 → 5 ≤ m.primeFactors.card →
    (∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors) →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

def H4 : Prop :=
  ∀ H : ℝ, 74500 ≤ H →
    ((∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)) ∧
    ((113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1.H2 := by
  intro h_supp h_bridge h_fin h_bench m hm _hcard5 hextr
  obtain ⟨hcard5, hconsec⟩ := h_supp m hm hextr
  by_cases hH : Real.log (m : ℝ) < 74500
  · exact h_fin m hm hH hcard5 hconsec hextr
  · have hH_ge : 74500 ≤ Real.log (m : ℝ) := le_of_not_gt hH
    obtain ⟨h_up, h_lo⟩ := h_bench (Real.log (m : ℝ)) hH_ge
    exact h_bridge m hm hH_ge h_up h_lo

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2
