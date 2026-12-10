import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1
import Mathlib

/-!
# Separation of Robin's `n = 1` Explicit-Formula Representation from the Zero-Sum Constant Evaluation
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H4_R1

open Real MeasureTheory Set

def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 300000 ≤ H →
    -(∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)

def H2 : Prop :=
  ∀ H : ℝ, 300000 ≤ H →
    (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) <
      (3 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1.H4 := by
  intro h_ef h_const hRH H hH
  exact (h_ef hRH H hH).trans (h_const H hH).le

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H4_R1
