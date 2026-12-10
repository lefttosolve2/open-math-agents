import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Structural Reduction `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 330 < n → n ≤ 345 →
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n

def H2 : Prop :=
  ∀ n : ℕ, 345 < n → n ≤ 5040 →
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo h5040
  by_cases hle : n ≤ 345
  · exact h1 n hlo hle
  · exact h2 n (by omega) h5040

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
