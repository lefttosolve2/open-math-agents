import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Discrete Abel Partial-Summation Reduction to Pure `Chebyshev.theta` (`1,000,000 ≤ H` to `∞`)

Reduces `RiemannHypothesis.robin_criterion_rhs...H2.R1.H2` (`1,000,000 ≤ H`) to:
* `H1`: Exact discrete Abel summation identity expressing `∑_{p ≤ N} 1 / p` purely in terms of
  `Chebyshev.theta` for all `N ≥ 2`,
* `H2`: Pure single-function `Chebyshev.theta` Meissel–Mertens inequality for `H ≥ 1,000,000`
  (every explicit prime sum eliminated in favor of `Chebyshev.theta` alone!).
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

open Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) =
      Chebyshev.theta (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) +
        ∑ k ∈ Finset.Icc 2 (N - 1),
          Chebyshev.theta (k : ℝ) *
            (1 / ((k : ℝ) * Real.log (k : ℝ)) -
              1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))

def H2 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    (Chebyshev.theta (⌊H⌋₊ : ℝ) / ((⌊H⌋₊ : ℝ) * Real.log (⌊H⌋₊ : ℝ)) +
      (∑ k ∈ Finset.Icc 2 (⌊H⌋₊ - 1),
        Chebyshev.theta (k : ℝ) *
          (1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))) -
      Real.log (Real.log H) -
      (eulerMascheroniConstant -
        ∑' n : ℕ, (if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0))) +
      (H - Chebyshev.theta H) / (H * Real.log H) ≤
      (11 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro habel htheta H hH
  have hN2 : 2 ≤ ⌊H⌋₊ := Nat.le_floor (by norm_num; linarith)
  rw [habel ⌊H⌋₊ hN2]
  exact htheta H hH

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
