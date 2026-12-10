import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Separation of Robin's `n = 1` Explicit-Formula Representation on `exp 30 < H`
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2_H3_R1

open Real MeasureTheory Set

private lemma exp30_ge_300k : (300000 : ℝ) ≤ exp 30 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (20 : ℕ) ≤ (exp 1) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 20
  rw [← exp_nat_mul] at hp
  have hlt : exp ((20 : ℕ) * (1 : ℝ)) ≤ exp 30 := exp_le_exp.mpr (by norm_num)
  have h20 : (300000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
  linarith

def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 300000 ≤ H →
    -(∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)

def H2 : Prop :=
  ∀ H : ℝ, exp 30 < H →
    (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) <
      (1 / 10 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro h_ef h_const hRH H hH
  have h300 : 300000 ≤ H := exp30_ge_300k.trans hH.le
  exact (h_ef hRH H h300).trans_lt (h_const H hH)

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2_H3_R1
