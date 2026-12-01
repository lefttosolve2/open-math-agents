import Mathlib

/-! # Error estimates in the L² norm of conforming FEM for Poisson's equation with mixed boundary conditions
https://mathoverflow.net/questions/313026

Weak formulation. `V` models the conforming energy space, `val` its volume
L² realization, `grad` its gradient in the gradient L² inner product space,
and `D,N` the Dirichlet and Neumann-side trace operators. The Neumann datum
is a functional on Neumann traces (in particular integration against h).
The dual hypotheses are homogeneous mixed solvability, energy stability and
regularity plus order-one energy approximation, not error estimates for the
primal Galerkin solution. `lift` allows even a discrete Dirichlet trace
that is only an approximation; take it zero for exact imposition.
-/
namespace OMA.S_mo_313026
open MeasureTheory

theorem main : ∀ {Ω V G B T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup T] [Module ℝ T]
    (val : V →ₗ[ℝ] Lp ℝ 2 μ) (grad : V →ₗ[ℝ] G)
    (D : V →ₗ[ℝ] B) (N : V →ₗ[ℝ] T) (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (g gh : B) (f : Lp ℝ 2 μ) (h : T →ₗ[ℝ] ℝ) (u uh : V),
    D u = g → uh ∈ S → D uh = gh →
    (∀ v, D v = 0 → inner ℝ (grad u) (grad v) = inner ℝ f (val v) + h (N v)) →
    (∀ v ∈ S, D v = 0 → inner ℝ (grad uh) (grad v) = inner ℝ f (val v) + h (N v)) →
    ∀ (mesh C K : ℝ), 0 < mesh → 0 ≤ C → 0 ≤ K →
    (∀ q : Lp ℝ 2 μ, ∃ z, D z = 0 ∧
      (∀ v, D v = 0 → inner ℝ (grad v) (grad z) = inner ℝ (val v) q) ∧
      ‖grad z‖ ≤ K * ‖q‖ ∧ ∃ zh ∈ S, D zh = 0 ∧ ‖grad (z-zh)‖ ≤ C * mesh * ‖q‖) →
    ∀ w ∈ S, D w = gh → ∀ lift, D lift = g-gh →
      ‖grad (u-uh)‖ ≤ ‖grad (u-w)‖ ∧
      ‖val (u-uh)‖ ≤ C * mesh * ‖grad (u-w)‖ + ‖val lift‖ + K * ‖grad lift‖ := by sorry
end OMA.S_mo_313026
