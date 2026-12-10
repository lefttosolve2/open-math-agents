import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Unified Monge Beam, Euler Overhang & Left-Support `θ`-Reaction for Robin's Benchmark

Unifies `RH ⟹ Robin` (`RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H1.R1.H2`) with the exact same 1D von Mangoldt beam
`∑_{n ∈ Icc 1 ⌊H⌋₊} Λ(n) / (n · log n)` used in `Lagarias ⟹ RH`, separating:
* `H1`: unconditional exact decomposition into the 1D von Mangoldt beam, the `p^(k+1) > ⌊H⌋₊`
  Euler overhang, and the left-support Chebyshev `θ`-reaction `-(θ(H) - H) / (H · log H)`.
* `H2`: explicit RH bound on the unified 1D beam + overhang + `θ`-reaction for `H > exp 30`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Real Finset ArithmeticFunction

/-- Exact unconditional unification onto the 1D von Mangoldt beam + Euler overhang + `θ`-reaction. -/
def H1 : Prop :=
  ∀ H : ℝ, 1 < H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      H / (H * Real.log H) =
    (∑ n ∈ Finset.Icc 1 ⌊H⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) +
    (∑ p ∈ Nat.primesLE ⌊H⌋₊,
      (-Real.log (1 - 1 / (p : ℝ)) -
        ∑ k ∈ Finset.range (Nat.log p ⌊H⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1))) -
    (Chebyshev.theta H - H) / (H * Real.log H)

/-- Unified 1D Mangoldt beam + Euler overhang + Chebyshev `θ`-reaction inequality under RH. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    (∑ n ∈ Finset.Icc 1 ⌊H⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) +
    (∑ p ∈ Nat.primesLE ⌊H⌋₊,
      (-Real.log (1 - 1 / (p : ℝ)) -
        ∑ k ∈ Finset.range (Nat.log p ⌊H⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1))) -
    (Chebyshev.theta H - H) / (H * Real.log H) + 1 / (⌊H⌋₊ : ℝ) <
    eulerMascheroniConstant + Real.log (Real.log H) +
      (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h_id h_rh hRH H hH
  have hH1 : 1 < H := by
    have he1 : (1 : ℝ) < exp 30 := by
      have := add_one_le_exp (30 : ℝ)
      linarith
    exact he1.trans hH
  have heq := h_id H hH1
  have hbound := h_rh hRH H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1_H2_R1
