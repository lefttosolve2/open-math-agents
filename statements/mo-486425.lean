import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From ordered edge statistics to point processes and correlations

Source https://mathoverflow.net/questions/486425 by Nomen nescio.
Argument and formalization by @siddsg7.

This addresses the requested link. It takes joint weak convergence of
every fixed number of largest rescaled points as input, e.g. an edge
universality theorem in the appropriate symmetry class. The determinantal
Airy limit pertains to the unitary class. No random matrix estimates are
assumed beyond the stated convergence when proving the bounded conclusion.

List the points in decreasing order, escaping to minus infinity. Pad a
finite row of length N by a decreasing tail below both −N and its minimum.
Padding never affects a fixed compact window for large N. Weak
uses bounded continuous cylinder tests, exactly finite-prefix convergence.

A local observable has a continuous formula on the first m points whenever
the next point lies below a fixed threshold a. This covers:

* Laplace tests exp(−Σ f(xᵢ)) for nonnegative continuous compactly supported
  f: sum only the first m terms, taking a below the support. These bounded
  tests give convergence in law of the point process in the vague topology.
* Integrals against k-point correlations are expectations of sums of
  nonnegative continuous compactly supported tests over ordered distinct
  k-tuples. Use the finite tuple sum on the first m points, taking a below
  every coordinate projection of the support. Split signed tests into
  positive and negative parts.

For the latter, the exact extra condition is asymptotic uniform
integrability, written as a bound on the mean lost by capping. For instance
one may bound higher local count moments. A small probability of missing
some point does not alone control a factorial moment. To see this, with
probability 1/N replace the N largest points by N distinct points in
(0,1), with the rest of the row below −N. This preserves every prefix
limit but adds one in the limit of the first correlation tested against
a compactly supported function equal to one on [0,1], whenever the
original means converge. This is an observation about the implication
from convergence in law alone, not a Wigner counterexample.
-/

namespace OMA.S_mo_486425

open MeasureTheory Filter Topology

noncomputable section

abbrev Row := ℕ → ℝ

def ordered (x : Row) := Antitone x ∧ Tendsto x atTop atBot

def prefixTest (m : ℕ) (g : Row → ℝ) : Prop :=
  Continuous g ∧ ∀ x y : Row, (∀ i, i < m → x i = y i) → g x = g y

def Weak (μ : ℕ → Measure Row) (ν : Measure Row) : Prop :=
  ∀ (m : ℕ) (g : Row → ℝ), prefixTest m g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
    Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))

def LocalTest (F : Row → ℝ) : Prop :=
  ∃ a : ℝ, ∀ m : ℕ, ∃ g, prefixTest m g ∧ ∀ x, ordered x → x m ≤ a → F x = g x

def cap (F : Row → ℝ) (k : ℕ) (x : Row) : ℝ := min (F x) k

def Tails (μ : ℕ → Measure Row) (F : Row → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ n in atTop,
    (∫ x, F x ∂(μ n)) ≤ (∫ x, cap F k x ∂(μ n)) + ε

def Claim : Prop :=
  ∀ (μ : ℕ → Measure Row) (ν : Measure Row)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν],
    (∀ n, ∀ᵐ x ∂(μ n), ordered x) → (∀ᵐ x ∂ν, ordered x) → Weak μ ν →
    ∀ F : Row → ℝ, Measurable F → (∀ x, 0 ≤ F x) → LocalTest F →
      Integrable F ν → (∀ n, Integrable F (μ n)) →
      ((∃ C, ∀ x, F x ≤ C) →
        Tendsto (fun n => ∫ x, F x ∂(μ n)) atTop (𝓝 (∫ x, F x ∂ν))) ∧
      (Tendsto (fun n => ∫ x, F x ∂(μ n)) atTop (𝓝 (∫ x, F x ∂ν)) ↔ Tails μ F)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_486425
