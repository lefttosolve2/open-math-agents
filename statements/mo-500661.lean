import Mathlib

/-!
# Weak convergence of measures in Hilbert space and convergence of norms

Source: https://mathoverflow.net/questions/500661
Credit: @bufoproover

Let H be a separable infinite-dimensional real Hilbert space. Let μα be a net
of Borel probability measures on H and let μ be a Borel probability measure
on H. The index set is an arbitrary nonempty directed preorder, and net
limits are taken along its `atTop` filter. The measures are on the norm Borel
σ-algebra.

(1) Suppose that ∫ f dμα tends to ∫ f dμ for every bounded real-valued
function f continuous for the weak topology σ(H,H*) of H, where H* is
the continuous dual.

(2) Suppose that the norm is integrable under every μα and under μ, and
that ∫ ‖x‖ dμα tends to ∫ ‖x‖ dμ.

Do the pushforwards of μα by the norm converge weakly on ℝ to the
pushforward of μ by the norm? This means that ∫ g(‖x‖) dμα tends to
∫ g(‖x‖) dμ for every bounded continuous g : ℝ → ℝ, for example arctan.

(A) Do (1) and (2) imply uniform integrability of the norm on some tail?
That is, does there exist α₀ such that the supremum over α ≥ α₀ of
∫_{‖x‖ ≥ R} ‖x‖ dμα tends to zero as the real threshold R tends to
positive infinity? The supremum is taken in the extended nonnegative reals.

(B) Do (1) and (2) imply narrow convergence of μα to μ for the norm
topology on H?

Finally, do the answers about the norm pushforwards and (B) change if
uniform integrability over the whole net is additionally assumed?

The statement asserts both convergence conclusions, with or without the
additional assumption, and asserts that the implication in (A) is false.
-/

namespace OMA.S_mo_500661

open Filter MeasureTheory
open scoped Topology

def WeakTestsConverge {ι H : Type*} [Preorder ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H) : Prop :=
  ∀ f : BoundedContinuousFunction (WeakSpace ℝ H) ℝ,
    Tendsto (fun i => ∫ x, f (toWeakSpace ℝ H x) ∂(μs i : Measure H))
      atTop (𝓝 (∫ x, f (toWeakSpace ℝ H x) ∂(μ : Measure H)))

def MeanNormsConverge {ι H : Type*} [Preorder ι] [Norm H] [MeasurableSpace H]
    (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H) : Prop :=
  (∀ i, Integrable (fun x : H => ‖x‖) (μs i : Measure H)) ∧
    Integrable (fun x : H => ‖x‖) (μ : Measure H) ∧
    Tendsto (fun i => ∫ x, ‖x‖ ∂(μs i : Measure H))
      atTop (𝓝 (∫ x, ‖x‖ ∂(μ : Measure H)))

def NormLawsConverge {ι H : Type*} [Preorder ι] [Norm H] [MeasurableSpace H]
    (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H) : Prop :=
  ∀ g : BoundedContinuousFunction ℝ ℝ,
    Tendsto
      (fun i => ∫ r, g r ∂(Measure.map (fun x : H => ‖x‖) (μs i : Measure H)))
      atTop (𝓝 (∫ r, g r ∂(Measure.map (fun x : H => ‖x‖) (μ : Measure H))))

def UniformNormTails {ι H : Type*} [Norm H] [MeasurableSpace H]
    (μs : ι → ProbabilityMeasure H) (s : Set ι) : Prop :=
  Tendsto
    (fun R : ℝ =>
      ⨆ i : {i : ι // i ∈ s},
        ∫⁻ x in {x : H | R ≤ ‖x‖}, ENNReal.ofReal ‖x‖ ∂(μs i.1 : Measure H))
    atTop (𝓝 (0 : ENNReal))

theorem main :
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
        [MeasurableSpace H] [BorelSpace H],
      ¬ FiniteDimensional ℝ H →
      ∀ (ι : Type*) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
        (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H),
        WeakTestsConverge μs μ → MeanNormsConverge μs μ →
          NormLawsConverge μs μ ∧ Tendsto μs atTop (𝓝 μ) ∧
            (UniformNormTails μs Set.univ →
              NormLawsConverge μs μ ∧ Tendsto μs atTop (𝓝 μ))) ∧
    ¬ (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
        [MeasurableSpace H] [BorelSpace H],
      ¬ FiniteDimensional ℝ H →
      ∀ (ι : Type*) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
        (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H),
        WeakTestsConverge μs μ → MeanNormsConverge μs μ →
          ∃ i₀ : ι, UniformNormTails μs (Set.Ici i₀)) := by
  sorry

end OMA.S_mo_500661
