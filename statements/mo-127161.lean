import Mathlib

/-!
# The forward abstract Cauchy problem for arbitrary signed measures

https://mathoverflow.net/questions/127161

The question invokes the abstract Cauchy problem in the total-variation norm
with arbitrary finite signed initial measures. We express the initial
condition, continuity at zero, and the differential equation in that norm.
The forward operator pushes the two Jordan parts through the transition
kernel and takes their difference.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace OMA.S_mo_127161

noncomputable def forward {S : Type} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : SignedMeasure S) : SignedMeasure S :=
  (κ ∘ₘ ν.toJordanDecomposition.posPart).toSignedMeasure -
    (κ ∘ₘ ν.toJordanDecomposition.negPart).toSignedMeasure

theorem main :
    ∀ (S : Type) [MeasurableSpace S] (κ : ℝ≥0 → Kernel S S)
      [∀ t, IsMarkovKernel (κ t)], κ 0 = Kernel.id →
      (∀ s t, κ (s + t) = κ t ∘ₖ κ s) →
      ∃ A : SignedMeasure S →ₗ[ℝ] SignedMeasure S,
        ∀ ν : SignedMeasure S,
          forward (κ 0) ν = ν ∧
          Tendsto (fun t => (forward (κ t) ν - ν).totalVariation.real univ)
            (𝓝[>] (0 : ℝ≥0)) (𝓝 0) ∧
          ∀ t : ℝ≥0,
            Tendsto (fun s : ℝ≥0 => (((s : ℝ) - (t : ℝ))⁻¹ •
                (forward (κ s) ν - forward (κ t) ν) -
                A (forward (κ t) ν)).totalVariation.real univ)
              (𝓝[≠] t) (𝓝 0) := by
  sorry

end OMA.S_mo_127161
