import Mathlib

/-!
# Weak convergence and convergence of mean norms in a Hilbert space
Source: https://mathoverflow.net/questions/500661

For a net of Borel probability measures on a separable infinite-dimensional real Hilbert space,
convergence on bounded weakly continuous tests and convergence of the finite mean norms imply
narrow convergence in the norm topology and convergence on bounded continuous tests of the norm.
These conclusions also hold if uniform integrability is assumed in addition.
For (A), a net indexed by the coordinatewise order on ℕ × ℕ meets the assumptions but has
no uniformly integrable tail. The lower bound in the theorem witnesses this at every cutoff.
The positive implications use finite-dimensional orthogonal projections. The post has no answer.
-/

namespace OMA.S_mo_500661

open MeasureTheory Filter
open scoped Topology

universe u v

/-- The two convergence hypotheses on a net of probability measures, including integrability
of the norm with respect to every measure in the net and its limit. -/
def WeakAndMeanNorm {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {ι : Type v} (l : Filter ι) (μ : Measure H) (ν : ι → Measure H) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, IsProbabilityMeasure (ν i)) ∧
  (∀ g : BoundedContinuousFunction (WeakSpace ℝ H) ℝ,
    Tendsto (fun i ↦ ∫ x, g (toWeakSpace ℝ H x) ∂ν i) l
      (𝓝 (∫ x, g (toWeakSpace ℝ H x) ∂μ))) ∧
  Integrable (fun x : H ↦ ‖x‖) μ ∧
  (∀ i, Integrable (fun x : H ↦ ‖x‖) (ν i)) ∧
  Tendsto (fun i ↦ ∫ x, ‖x‖ ∂ν i) l (𝓝 (∫ x, ‖x‖ ∂μ))

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H],
      ¬ FiniteDimensional ℝ H →
      (∀ (ι : Type v) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (μ : Measure H) (ν : ι → Measure H),
        WeakAndMeanNorm atTop μ ν →
        (∀ g : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun i ↦ ∫ x, g ‖x‖ ∂ν i) atTop (𝓝 (∫ x, g ‖x‖ ∂μ))) ∧
        (∀ f : BoundedContinuousFunction H ℝ,
          Tendsto (fun i ↦ ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)))) ∧
      (∃ (μ : Measure H) (ν : ℕ × ℕ → Measure H),
        WeakAndMeanNorm atTop μ ν ∧
        ∀ i₀ : ℕ × ℕ, ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, ∃ i : ℕ × ℕ, i₀ ≤ i ∧
          η ≤ ∫ x in {x : H | R ≤ ‖x‖}, ‖x‖ ∂ν i) := by
  sorry

end OMA.S_mo_500661
