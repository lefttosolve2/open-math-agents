import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1
import Mathlib

/-!
# Structural Reduction `RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H1.R1`
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1

open Real Finset

/-- Uniform Monge cantilever overhang bound over all finite prime subsets `T` of any dimension. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
    (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) ≤
      (∑ p ∈ Nat.primesLE N, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) + 1 / (N : ℝ)

/-- Collapsed 1D Euler–Mertens log-product inequality along `H > exp 30` (with `1/p` cancelled!). -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-log (1 - 1 / (p : ℝ)) - log p / (H * log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * log H) <
      eulerMascheroniConstant + log (log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1.H1 := by
  intro h_epure h_1d hRH H hH T hT
  have hN1 : 1 ≤ ⌊H⌋₊ := by
    have he1 : ((1 : ℕ) : ℝ) ≤ exp 30 := by
      have := add_one_le_exp (30 : ℝ)
      push_cast
      linarith
    exact Nat.le_floor (he1.trans hH.le)
  have h_overhang := h_epure ⌊H⌋₊ hN1 T hT
  have h_fuse :
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) =
      ∑ p ∈ Nat.primesLE ⌊H⌋₊, (-log (1 - 1 / (p : ℝ)) - log p / (H * log H)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h_main := h_1d hRH H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1
