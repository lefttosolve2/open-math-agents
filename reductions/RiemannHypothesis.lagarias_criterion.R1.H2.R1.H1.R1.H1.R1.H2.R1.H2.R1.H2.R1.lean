import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Monge Beam Equilibrium & Support-Reaction Slicing for `Lagarias ⟹ RH`

Decomposes the 1D von Mangoldt beam increment limit (`RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`) via structural
mechanics (summation-by-parts equilibrium of a loaded 1D beam on `[x, y]` as `y → ∞`):
* `H1`: exact finite-span beam equilibrium (Abel–Stieltjes identity) for `2 ≤ x ≤ y`.
* `H2`: unconditional right-support reaction damping `(ψ(y) - y) / (y · log y) → 0`.
* `H3`: eventual Bochner integrability of `(ψ(t) - t) · ((1 / log t + 1 / (log t)^2) / t^2)`
  on `(x, ∞)`.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter Finset Real Set MeasureTheory ArithmeticFunction

/-- Exact finite-span beam equilibrium (Abel–Stieltjes identity) for `2 ≤ x ≤ y`. -/
def H1 : Prop :=
  ∀ x y : ℝ, 2 ≤ x → x ≤ y →
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
    (log (log y) - log (log x)) =
    (Chebyshev.psi y - y) / (y * log y) -
    (Chebyshev.psi x - x) / (x * log x) +
    ∫ t in Ioc x y, (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2)

/-- Unconditional Chebyshev damping of the right-support reaction as `y → ∞`. -/
def H2 : Prop :=
  Tendsto (fun y : ℝ ↦ (Chebyshev.psi y - y) / (y * log y)) atTop (nhds 0)

/-- Eventual Bochner integrability of the 1D Chebyshev beam deflection kernel on `(x, ∞)`. -/
def H3 : Prop :=
  ∀ᶠ x : ℝ in atTop,
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2))
      (Ioi x)

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h_eq h_damp h_int
  dsimp only [OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  filter_upwards [eventually_ge_atTop (2 : ℝ), h_int] with x hx2 hx_int
  let g : ℝ → ℝ := fun t ↦ (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2)
  have h_ioi : Tendsto (fun y : ℝ ↦ ∫ t in Ioc x y, g t) atTop (nhds (∫ t in Ioi x, g t)) := by
    refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hx_int tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact intervalIntegral.integral_of_le hxy
  have h_rhs :
      Tendsto (fun y : ℝ ↦
        (Chebyshev.psi y - y) / (y * log y) -
        (Chebyshev.psi x - x) / (x * log x) +
        ∫ t in Ioc x y, g t) atTop
      (nhds ((∫ t in Ioi x, g t) - (Chebyshev.psi x - x) / (x * log x))) := by
    have h_comb := (h_damp.sub (tendsto_const_nhds (x := (Chebyshev.psi x - x) / (x * log x)))).add h_ioi
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h_comb
  refine h_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop x] with y hxy
  exact (h_eq x y hx2 hxy).symm

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
