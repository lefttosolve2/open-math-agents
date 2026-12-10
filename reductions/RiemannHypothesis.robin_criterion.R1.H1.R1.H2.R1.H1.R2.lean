import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1
import Mathlib

/-!
# Unified 1D Rosser–Schoenfeld–Mertens Upper Beam for `Robin R1.H1.R1.H2.R1.H1`

Decomposes Robin's conditional upper prime benchmark (`exp 30 < H`) onto the exact same
3-piece Rosser–Schoenfeld–Mertens 1D Chebyshev beam (`54/25 + 1/10 = 113/50`):
* `H1`: unconditional Rosser–Schoenfeld–Mertens prime-reciprocal collapse for `3 ≤ H` and `∀ T`.
* `H2`: conditional prime-power Chebyshev gap `Y_2(1, H) ≤ (54/25) · H^(-1/2) / log H` for `300,000 ≤ H`.
* `H3`: conditional `n = 1` weighted `ψ`-error tail `-Y_y(1, H) < (1/10) · H^(-1/2) / log H` for `exp 30 < H`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2

open Real Finset Set MeasureTheory

def H1 : Prop :=
  ∀ H : ℝ, 3 ≤ H → ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
    (∑ p ∈ T, -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - Real.log (p : ℝ) / (H * Real.log H))) +
      H / (H * Real.log H) ≤
      eulerMascheroniConstant + Real.log (Real.log H) +
        (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) -
        (∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2))

def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 300000 ≤ H →
    (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (54 / 25 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H3 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    -(∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) <
      (1 / 10 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

private lemma exp30_gt_300000 : (300000 : ℝ) ≤ exp 30 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (20 : ℕ) ≤ (exp 1) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 20
  rw [← exp_nat_mul] at hp
  have hlt : exp ((20 : ℕ) * (1 : ℝ)) ≤ exp 30 := exp_le_exp.mpr (by norm_num)
  have h20 : (300000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
  linarith

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1.H1 := by
  intro h_mert h_y2 h_yy hRH H hH T hT
  have h300 : 300000 ≤ H := exp30_gt_300000.trans hH.le
  have hm := h_mert H (by linarith) T hT
  have hy2 := h_y2 hRH H h300
  have hyy := h_yy hRH H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2
