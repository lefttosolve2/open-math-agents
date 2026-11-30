import Mathlib

/-!
# Transferring the Markov ergodic limit from canonical paths

Matheus Manzatto, Birkhoff ergodic theorem for ergodic Markov processes.
https://mathoverflow.net/questions/409273

The canonical chain and the original realization have matching probabilities
on finite initial cylinders. The almost-sure ergodic limit on canonical paths
then gives the same limit for the original realization, as asked in the post.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_409273

theorem main : ∀ {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    (P : Measure Ω) [IsProbabilityMeasure P] (Ppath : Measure (ℕ → M))
    (μ : Measure M) (X : ℕ → Ω → M) (hX : ∀ i, Measurable (X i))
    (hcylinder : ∀ (n : ℕ) (A : ℕ → Set M), (∀ i, MeasurableSet (A i)) →
      Ppath {x | ∀ i < n, x i ∈ A i} = P {ω | ∀ i < n, X i ω ∈ A i})
    (f : M → ℝ)
    (hcanonical : ∀ᵐ x ∂Ppath,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (x i)) / n)
        atTop (𝓝 (∫ y, f y ∂μ))),
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω)) / n)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  sorry

end OMA.S_mo_409273
