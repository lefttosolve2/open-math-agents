import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2
import Mathlib

/-!
# Separation of Upper and Lower `74,500 ≤ H` Prime Benchmarks in `Lagarias H4.R2.H4`
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1

open Real Finset

/-- Upper 1D prime benchmark for `74500 ≤ H` under `RiemannHypothesis`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

/-- Lower prime-square benchmark for `74500 ≤ H` under `RiemannHypothesis`. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2.H4 := by
  intro h_up h_lo hRH H hH
  exact ⟨h_up hRH H hH, h_lo hRH H hH⟩

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1
