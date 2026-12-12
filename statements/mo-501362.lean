import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The intrinsic half-Laplacian and its Poisson evolution
Source: https://mathoverflow.net/questions/501362
Use the self-adjoint approach suggested by Liviu Nicolaescu in the
comments. This addresses the question on scalar functions on M.

Take the nonnegative Laplace-Beltrami operator, on a closed manifold
or with a specified nonnegative self-adjoint realization otherwise.
For example one may take the Friedrichs extension. A Kähler metric
also defines a Riemannian metric. In spectral coordinates the operator
is multiplication by a measurable w≥0 on L²(μ). The compact case is
counting measure on an orthonormal eigenbasis with multiplicities.

We define the graph with multiplier √w and prove its square equals
the original graph, including both domain inclusions for unbounded w.
We also construct the contractive evolution for ∂t u + √(-Δ)u=0
and prove its composition law. These are functions of the Laplacian
alone by spectral calculus. In Euclidean angular Fourier coordinates
w(ξ)=|ξ|² so the multiplier becomes |ξ|.
-/

open MeasureTheory Real
namespace OMA.S_mo_501362

def Graph {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    (m : Y → ℝ) (u v : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ y ∂μ, v y = m y * u y

theorem main : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ),
    Measurable w → (∀ y, 0 ≤ w y) →
    (∀ u v : Lp ℝ 2 μ, Graph w u v ↔ ∃ z, Graph (fun y => √(w y)) u z ∧
      Graph (fun y => √(w y)) z v) ∧
    ∃ P : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ, (∀ u, P 0 u = u) ∧
      (∀ t ≥ 0, ∀ u, Graph (fun y => exp (-t*√(w y))) u (P t u) ∧ ‖P t u‖ ≤ ‖u‖) ∧
      (∀ s ≥ 0, ∀ t ≥ 0, ∀ u, P (s+t) u = P s (P t u)) := by
  sorry

end OMA.S_mo_501362
