import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Transferring both Euclidean Sobolev embeddings to compact manifolds
Source: https://mathoverflow.net/questions/477565
Use Taylor's Euclidean results cited in the question. See also
samuelmichelich's desk note about the endpoints.

Let k be any real order. Use the chart definition of the space:
for a finite subordinate smooth partition take g i to be the
localized function in ℝ^d, extended by zero. Every g i belongs to
the Euclidean space S. Choose continuous representatives there
when the Euclidean theorem gives them. With compactly contained
patches U i, chart φ i pushes the restricted volume to a measure
bounded by a finite constant times Lebesgue measure ν (bounded
volume density). Extend each chart arbitrarily outside its patch.
Each contribution vanishes near the outside by subordination, and
the sum represents the given function almost everywhere.

We prove the entire transfer for arbitrary such data and arbitrary
Euclidean S. Apply the first implication when kp<d with 1/q=1/p-k/d
and the second when kp>d. Thus fractional orders work just as well
whenever the corresponding Euclidean theorem holds (in particular
for Bessel potentials with 1<p<∞). Use the integer W^{k,1} estimates
at p=1, without assuming a strong fractional Bessel endpoint theorem.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace OMA.S_mo_477565

theorem main : ∀ {I M E : Type} [Fintype I] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure M) (ν : Measure E) (U : I → Set M) (φ : I → M → E)
    (g : I → E → ℝ) (f : M → ℝ) (S : Set (E → ℝ)) (q : ℝ≥0∞),
    (∀ i, IsOpen (U i)) → (∀ i, ContinuousOn (φ i) (U i)) →
    (∀ i, AEMeasurable (φ i) (μ.restrict (U i))) →
    (∀ i, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (μ.restrict (U i)).map (φ i) ≤ c • ν) →
    (∀ i, g i ∈ S) →
    (∀ i x, x ∉ U i → ∀ᶠ y in 𝓝 x, (U i).indicator (g i ∘ φ i) y = 0) →
    f =ᵐ[μ] (fun x => ∑ i, (U i).indicator (g i ∘ φ i) x) →
    ((∀ v ∈ S, MemLp v q ν) → MemLp f q μ) ∧
    ((∀ v ∈ S, Continuous v) → (∃ h : M → ℝ, Continuous h ∧ f =ᵐ[μ] h) ∧ MemLp f ∞ μ) := by
  sorry

end OMA.S_mo_477565
