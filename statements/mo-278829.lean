import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.PiNat

/-!
Source: https://mathoverflow.net/questions/278829

The source asks for an explicit complete metric space whose 1-Wasserstein space of
probability measures is incomplete. The existence question depends on a set-theoretic
assumption. A countably additive probability measure on a power set with null singletons
is equivalent to the existence of a real-valued measurable cardinal.

Given such a measure, the first assertion constructs a bounded complete nonseparable
metric space and a Cauchy sequence with no transport limit. The last clause gives a
bounded 1-Lipschitz test witnessing failure of convergence against each proposed limit,
so the same example works for the dual definition discussed in the source. The cost
uses measures on the Borel product, where the distance function is measurable.

The second assertion supplies the converse reduction. In the absence of such power-set
measures, each sequence is concentrated on a common closed separable subspace. In a
complete space this subspace is complete, and moving the laws and their couplings to it
preserves transport costs. Thus the usual separable Wasserstein completeness theorem
rules out a counterexample in this case.
-/

namespace OMA.S_mo_278829

open Set MeasureTheory
open scoped ENNReal

universe u

/-- A probability measure on all subsets, giving each singleton zero mass. -/
def HasDiffusePowerSetMeasure : Prop :=
  ∃ (α : Type u) (μ : @Measure α ⊤),
    μ univ = 1 ∧ ∀ a : α, μ {a} = 0

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] in
/-- The infimum of mean transport costs over probability measures on the Borel product
having the specified marginals. -/
noncomputable def wassersteinOne (μ ν : Measure X) : ℝ≥0∞ :=
  letI : MeasurableSpace (X × X) := borel _
  sInf {r | ∃ γ : Measure (X × X), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    r = ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂γ}

theorem main :
    (HasDiffusePowerSetMeasure.{u} →
      ∃ (X : Type u) (_ : MetricSpace X) (_ : MeasurableSpace X),
        BorelSpace X ∧ CompleteSpace X ∧ ¬ TopologicalSpace.SeparableSpace X ∧
        (∀ x y : X, dist x y ≤ 1) ∧
        ∃ ν : ℕ → ProbabilityMeasure X,
          (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n m : ℕ, N ≤ n → N ≤ m →
            wassersteinOne (ν n : Measure X) (ν m) < ε) ∧
          (∀ η : ProbabilityMeasure X, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ N, ∃ n ≥ N,
            ε ≤ wassersteinOne (ν n : Measure X) (η : Measure X)) ∧
          (∀ η : ProbabilityMeasure X, ∃ f : X → ℝ,
            LipschitzWith 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
            (0 < ∫ x, f x ∂(η : Measure X)) ∧
            ∃ N : ℕ, ∀ n ≥ N, (∫ x, f x ∂(ν n : Measure X)) = 0)) ∧
    (¬ HasDiffusePowerSetMeasure.{u} →
      ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (ν : ℕ → ProbabilityMeasure X),
        ∃ S : Set X, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧
          ∀ n, (ν n : Measure X) Sᶜ = 0) := by
  sorry

end OMA.S_mo_278829
