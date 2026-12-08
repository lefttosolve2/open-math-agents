import Mathlib

/-!
# Asymptotically invariant maps and strongly ergodic actions

Source: https://mathoverflow.net/questions/310695
Credit: @bufoproover

Let a countable group Γ act strongly ergodically on a probability space (X, μ),
and let σₖ : X → Y be measurable maps into a complete separable metric space Y
with its Borel σ-algebra. Suppose that for μ-almost every x, simultaneously for
every γ ∈ Γ, the distance between σₖ(x) and σₖ(γ • x) tends to zero as k tends
to infinity.

Must the maps be asymptotically constant, in the sense that the distance
between σₖ(x) and σₖ(y) tends to zero for almost every pair (x, y) with respect
to μ × μ? The theorem states the affirmative form of this question.

All sequences are indexed by the natural numbers starting at zero. The action
is by measure-preserving transformations. Strong ergodicity means that for every
sequence of measurable sets Aₙ, if the measure of the symmetric difference of
Aₙ and γ • Aₙ tends to zero for every γ ∈ Γ, then μ(Aₙ)(1 − μ(Aₙ)) tends to zero.
-/

namespace OMA.S_mo_310695

open Filter MeasureTheory
open scoped Pointwise Topology

def StronglyErgodic (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
    ∀ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) →
      (∀ γ : Γ, Tendsto (fun n => μ (symmDiff (A n) (γ • A n))) atTop (𝓝 0)) →
      Tendsto (fun n => μ.real (A n) * (1 - μ.real (A n))) atTop (𝓝 0)

theorem main :
    ∀ (Γ : Type _) (X : Type _) (Y : Type _)
      [Group Γ] [Countable Γ] [MeasurableSpace X] [MulAction Γ X]
      [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
      [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ],
      StronglyErgodic Γ μ →
      ∀ σ : ℕ → X → Y, (∀ k, Measurable (σ k)) →
        (∀ᵐ x ∂μ, ∀ γ : Γ,
          Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
        (∀ᵐ p ∂(μ.prod μ),
          Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_310695
