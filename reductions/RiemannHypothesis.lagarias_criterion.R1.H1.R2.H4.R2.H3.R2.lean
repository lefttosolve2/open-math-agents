import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2
import Mathlib

/-!
# Vectorized Multi-Block Super-Compression of `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R2.H3`
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H3_R2

open Real Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m : ℕ, 5040 < m →
    (∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors) →
    (∃ e : ℝ, (1 : ℝ) / 156 < e ∧
      e ≤ (1 : ℝ) / 28 ∧
      ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → Real.log (m : ℝ) < 74500 → 5 ≤ m.primeFactors.card →
    (∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors) →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 156 ∧
      ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2.H3 := by
  intro h_slice h_rest m hm hlog hcard5 hconsec hextr
  obtain ⟨e, he0, he_top, hmax⟩ := hextr
  by_cases hcut : e ≤ (1 : ℝ) / 156
  · exact h_rest m hm hlog hcard5 hconsec ⟨e, he0, hcut, hmax⟩
  · exact h_slice m hm hconsec ⟨e, lt_of_not_ge hcut, he_top, hmax⟩

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H3_R2
