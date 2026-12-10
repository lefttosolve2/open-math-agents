import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Monge 2D-Sheet-to-1D-Beam Projection for the Final Leaf of `Lagarias ⟹ RH`

Unfolds the 2D prime-power lattice `(p, k)` (`p ≤ ⌊x⌋₊`, `k < log_p ⌊x⌋₊`) onto the 1D
von Mangoldt beam `∑_{n ∈ Icc 1 ⌊x⌋₊} Λ(n) / (n · log n)`:
* `H1`: exact Monge sheet-to-beam projection identity for every `x : ℝ`.
* `H2`: 1D Abel-beam asymptotic increment limit along `y → ∞`.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Finset Real Set MeasureTheory ArithmeticFunction

/-- Exact Monge projection from the 2D prime-power sheet `(p, k)` onto the 1D Mangoldt beam `n`. -/
def H1 : Prop :=
  ∀ x : ℝ,
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.range (Nat.log p ⌊x⌋₊),
      ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)) =
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)

/-- Pure 1D von Mangoldt beam increment limit as `y → ∞` (freed of the 2D `(p, k)` lattice). -/
def H2 : Prop :=
  ∀ᶠ x : ℝ in atTop,
    Tendsto (fun y : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
      (log (log y) - log (log x))) atTop
      (nhds ((∫ t in Ioi x, (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2)) -
        (Chebyshev.psi x - x) / (x * log x)))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h_sheet h_beam
  dsimp only [OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2]
  filter_upwards [h_beam] with x hx
  refine hx.congr fun y => ?_
  rw [h_sheet y, h_sheet x]

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
