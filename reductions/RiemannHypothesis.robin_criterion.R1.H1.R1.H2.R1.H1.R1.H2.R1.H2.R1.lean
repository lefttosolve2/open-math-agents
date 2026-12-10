import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Elimination of the Prime-Power Euler Overhang & Floor Reaction in Robin's Benchmark

Slices off the infinite Euler overhang `p^(k+1) > ⌊H⌋₊` and cantilever floor term `1 / ⌊H⌋₊`
from `RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2`:
* `H1`: unconditional buckling-point bound across `H^(1/4)`, `H^(1/3)`, `√H`, reducing the
  entire overhang + `1 / ⌊H⌋₊` to the pure prime-square sum `∑_{√H < p ≤ H} 1 / (2 p^2)`
  plus `(1 / 2) · H^(-2/3)`.
* `H2`: overhang-free 1D Robin inequality in terms of the 1D Mangoldt beam, the pure prime-square
  block, and the Chebyshev `θ`-reaction.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Real Finset ArithmeticFunction

/-- Unconditional reduction of the `p^(k+1) > ⌊H⌋₊` Euler overhang + `1 / ⌊H⌋₊` to prime squares. -/
def H1 : Prop :=
  ∀ H : ℝ, exp 30 < H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊,
      (-Real.log (1 - 1 / (p : ℝ)) -
        ∑ k ∈ Finset.range (Nat.log p ⌊H⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1))) +
      1 / (⌊H⌋₊ : ℝ) ≤
    (∑ p ∈ (Finset.Ioc ⌊Real.sqrt H⌋₊ ⌊H⌋₊).filter Nat.Prime, 1 / (2 * (p : ℝ) ^ 2)) +
      (1 / 2 : ℝ) * H ^ (-(2 / 3 : ℝ))

/-- Overhang-free 1D Mangoldt beam + prime-square block + Chebyshev `θ`-reaction bound under RH. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    (∑ n ∈ Finset.Icc 1 ⌊H⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) +
    (∑ p ∈ (Finset.Ioc ⌊Real.sqrt H⌋₊ ⌊H⌋₊).filter Nat.Prime, 1 / (2 * (p : ℝ) ^ 2)) -
    (Chebyshev.theta H - H) / (H * Real.log H) +
    (1 / 2 : ℝ) * H ^ (-(2 / 3 : ℝ)) <
    eulerMascheroniConstant + Real.log (Real.log H) +
      (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h_ov h_core hRH H hH
  have hov := h_ov H hH
  have hcore := h_core hRH H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
