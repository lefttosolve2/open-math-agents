import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Endpoint `Chebyshev.theta H` Cancellation in the Meissel–Mertens Core (`1,000,000 ≤ H` to `∞`)

Reduces `RiemannHypothesis.robin_criterion_rhs...H2.R1.H2.R1.H2` (`1,000,000 ≤ H`) to:
* `H1`: Unconditional cancellation of the upper-endpoint `Chebyshev.theta` terms:
  `θ(⌊H⌋₊) / (⌊H⌋₊ log ⌊H⌋₊) + (H - θ(H)) / (H log H) < 1 / log H + (1 / 5) * (H ^ (-1/2) * (log H)⁻¹)`
  for all `H ≥ 1,000,000` to `∞`,
* `H2`: Pure interior Abel sum inequality (`k ≤ ⌊H⌋₊ - 1`) with error budget `(2 : ℝ) / (√H log H)`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    Chebyshev.theta (⌊H⌋₊ : ℝ) / ((⌊H⌋₊ : ℝ) * Real.log (⌊H⌋₊ : ℝ)) +
      (H - Chebyshev.theta H) / (H * Real.log H) <
      1 / Real.log H + (1 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H2 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    1 / Real.log H +
      (∑ k ∈ Finset.Icc 2 (⌊H⌋₊ - 1),
        Chebyshev.theta (k : ℝ) *
          (1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))) -
      Real.log (Real.log H) -
      (eulerMascheroniConstant -
        ∑' n : ℕ, (if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0)) ≤
      (2 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hend hint H hH
  have h1 := hend H hH
  have h2 := hint H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
