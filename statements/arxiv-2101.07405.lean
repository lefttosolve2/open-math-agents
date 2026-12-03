import Mathlib

/-!
# Bounds on the stationary chemotaxis profile

Guangyi Hong and Zhian Wang, *Asymptotic stability of exogenous chemotaxis
systems with physical boundary conditions*, Lemma 3.2, equations (3.11) and
(3.12).
https://arxiv.org/abs/2101.07405

The positive stationary solution from Proposition 2.1 is bounded above and
away from zero on the closed interval. Its chemical profile v satisfies the
pointwise gradient estimate D (v')² ≤ v² u, including at the endpoints.
-/

namespace OMA.S_arxiv_2101_07405

open Set MeasureTheory
open scoped ContDiff

abbrev I := Ioo (0 : ℝ) 1
abbrev J := Icc (0 : ℝ) 1

noncomputable def profileDeriv (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f J

structure StationaryProfile (D M vStar : ℝ) (u v : ℝ → ℝ) : Prop where
  diffusion_pos : 0 < D
  mass_pos : 0 < M
  u_regular : ContDiffOn ℝ 1 u J
  v_regular : ContDiffOn ℝ 1 v J
  u_smooth : ContDiffOn ℝ ∞ u I
  v_smooth : ContDiffOn ℝ ∞ v I
  u_equation : ∀ x ∈ I, deriv (profileDeriv u) x = deriv (fun y => u y * profileDeriv v y) x
  v_equation : ∀ x ∈ I, HasDerivAt (profileDeriv v) (u x * v x / D) x
  mass : (∫ x in I, u x) = M
  flux_left : profileDeriv u 0 = u 0 * profileDeriv v 0
  flux_right : profileDeriv u 1 = u 1 * profileDeriv v 1
  v_left : v 0 = vStar
  v_right : v 1 = vStar
  u_formula : ∀ x ∈ J, u x = M / (∫ y in I, Real.exp (v y)) * Real.exp (v x)
  u_positive : ∀ x ∈ J, 0 < u x
  v_positive : ∀ x ∈ J, 0 < v x
  v_upper : ∀ x ∈ J, v x ≤ vStar

theorem main : ∀ (D M vStar : ℝ) (u v : ℝ → ℝ), StationaryProfile D M vStar u v →
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ J, C⁻¹ ≤ u x ∧ u x ≤ C ∧ C⁻¹ ≤ v x ∧ v x ≤ C) ∧
    (∀ x ∈ J, D * profileDeriv v x ^ 2 ≤ v x ^ 2 * u x) := by
  sorry

end OMA.S_arxiv_2101_07405
