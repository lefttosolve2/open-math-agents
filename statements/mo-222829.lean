import Mathlib

/-!
# Uniform convergence of best L1 polynomial approximations
Source: https://mathoverflow.net/questions/222829

Uniform convergence can fail on the full interval [-1,1]. There is a
continuous real function and a sequence of its Lebesgue L1-best polynomials
of degrees at most n whose absolute endpoint values are unbounded. This is
a counterexample in dimension one, where ordinary degree is total degree.

A sufficient condition on this interval is that there are degree-at-most-n
uniform approximants with error o((n+1)⁻²). Under that condition every sequence
of L1-best polynomials converges uniformly. The norm topology on continuous
maps on the interval is the topology of uniform convergence.
-/

namespace OMA.S_mo_222829

open Filter MeasureTheory
open scoped Polynomial Topology

abbrev interval : Set ℝ := Set.Icc (-1 : ℝ) 1

noncomputable def loss (f : C(interval, ℝ)) (p : ℝ[X]) : ℝ :=
  ∫ x : interval, |p.eval (x : ℝ) - f x| ∂(Measure.comap Subtype.val volume)

def IsBestApproximation (f : C(interval, ℝ)) (n : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ n ∧ ∀ q : ℝ[X], q.natDegree ≤ n → loss f p ≤ loss f q

theorem main :
    (∃ (f : C(interval, ℝ)) (p : ℕ → ℝ[X]),
      (∀ n, IsBestApproximation f n (p n)) ∧
      ∀ B : ℕ, ∃ n : ℕ, (B : ℝ) < |(p n).eval 1|) ∧
    ∀ (f : C(interval, ℝ)) (p q : ℕ → ℝ[X]),
      (∀ n, IsBestApproximation f n (p n)) →
      (∀ n, (q n).natDegree ≤ n) →
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 * ‖(q n).toContinuousMapOn interval - f‖)
        atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (p n).toContinuousMapOn interval) atTop (𝓝 f) := by
  sorry

end OMA.S_mo_222829
