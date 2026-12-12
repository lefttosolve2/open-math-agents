import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1
import Mathlib

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1

open Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ H : ℝ, 74500 ≤ H → H < 150000 →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H2 : Prop :=
  ∀ H : ℝ, 150000 ≤ H → H < 225000 →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H3 : Prop :=
  ∀ H : ℝ, 225000 ≤ H → H < 300000 →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H4 : Prop :=
  ∀ H : ℝ, 300000 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4 H hlo
  by_cases c1 : H < 150000
  · exact h1 H hlo c1
  · by_cases c2 : H < 225000
    · exact h2 H (by linarith) c2
    · by_cases c3 : H < 300000
      · exact h3 H (by linarith) c3
      · exact h4 H (by linarith)

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1
