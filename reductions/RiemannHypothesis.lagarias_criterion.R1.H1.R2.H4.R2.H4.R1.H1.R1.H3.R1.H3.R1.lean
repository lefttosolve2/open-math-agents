import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H3_R1
open Real Finset MeasureTheory Set

def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
    (2 - 2 * (Real.log H)⁻¹ + 8 * ((Real.log H)⁻¹) ^ 2) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) -
      24 * (∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹) +
    (3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹ +
    (5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹ +
    ((202 / 1815 : ℝ) * H ^ (-(3 / 4 : ℝ)) +
     (504 / 3025 : ℝ) * H ^ (-(5 / 6 : ℝ)) +
     (302 / 1089 : ℝ) * H ^ (-(9 / 10 : ℝ))) * (Real.log H)⁻¹

def H2 : Prop :=
  ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    (2 - 2 * (Real.log H)⁻¹ + 8 * ((Real.log H)⁻¹) ^ 2) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) -
      24 * (∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹) +
    (3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹ +
    (5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹ +
    ((202 / 1815 : ℝ) * H ^ (-(3 / 4 : ℝ)) +
     (504 / 3025 : ℝ) * H ^ (-(5 / 6 : ℝ)) +
     (302 / 1089 : ℝ) * H ^ (-(9 / 10 : ℝ))) * (Real.log H)⁻¹ ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 hRH H hlo hhi
  exact (h1 hRH H hlo).trans (h2 H hlo hhi)

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H3_R1
