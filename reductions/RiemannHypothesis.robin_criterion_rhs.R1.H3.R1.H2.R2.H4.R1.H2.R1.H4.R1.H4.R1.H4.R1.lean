import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Infinite Analytical Mertens–Chebyshev Tail Reduction (`1,000,000 ≤ H`)

Reduces `RiemannHypothesis.robin_criterion_rhs...H4` (`1,000,000 ≤ H` to `∞`) to:
* `H1`: Exact algebraic rewrite into `Chebyshev.theta H` and unconditional elimination of the
  floor-discretization error `1 / ⌊H⌋₊ < (3 / 50) * (H ^ (-(1 / 2)) * (log H)⁻¹)` for all `H ≥ 10⁶`,
* `H2`: Explicit Schoenfeld–Mertens–Chebyshev asymptotic bound
  `(∑_{p ≤ H} -log(1 - 1/p) - γ - log log H) + (H - θ(H)) / (H log H) ≤ (11 / 5) / (√H log H)`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1

open Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      H / (H * Real.log H) =
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) +
        (H - Chebyshev.theta H) / (H * Real.log H) ∧
    1 / (⌊H⌋₊ : ℝ) < (3 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H2 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) -
      eulerMascheroniConstant - Real.log (Real.log H) +
      (H - Chebyshev.theta H) / (H * Real.log H) ≤
      (11 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 H hH
  obtain ⟨hrew, hfloor⟩ := h1 H hH
  have hcore := h2 H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
