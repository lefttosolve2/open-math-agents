import Mathlib

/-!
# Integrating with samples from a Markov chain

MathOverflow 41855, How to do integration using MCMC?
https://mathoverflow.net/questions/41855

For an invariant probability law with known density p relative to volume on V,
average f / p along the chain. For the uniform law, 1 / p is the volume of V.
The estimator is unbiased for a stationary start and is strongly consistent
whenever the samples satisfy the ergodic law for integrable observables.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace OMA.S_mo_41855

noncomputable def sampleMean {α Ω : Type*} (X : ℕ → Ω → α) (g : α → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, g (X i ω)) / n

theorem main :
    ∀ {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Set α) (p : α → ℝ≥0) (_ : Measurable p)
    (_ : ∀ᵐ x ∂μ.restrict V, p x ≠ 0)
    (f : α → ℝ) (_ : IntegrableOn f V μ) (X : ℕ → Ω → α),
    let ν := (μ.restrict V).withDensity (fun x => (p x : ℝ≥0∞))
    let g := fun x => f x / (p x : ℝ)
    ( (∀ i, MeasurePreserving (X i) P ν) →
        ∀ n : ℕ, 0 < n → (∫ ω, sampleMean X g n ω ∂P) = ∫ x in V, f x ∂μ) ∧
    ( (∀ u : α → ℝ, Integrable u ν →
        ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X u n ω)
          atTop (𝓝 (∫ x, u x ∂ν))) →
      ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X g n ω)
        atTop (𝓝 (∫ x in V, f x ∂μ))) := by
  sorry

end OMA.S_mo_41855
