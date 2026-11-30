import Mathlib

/-!
# Strong infinite divisibility and continuous convolution semigroups

Iosif Pinelis, MathOverflow question 294274, https://mathoverflow.net/questions/294274.
The continuous version asks whether every convolution root of a strongly infinitely
divisible probability measure embeds in a weakly continuous convolution semigroup.
-/

namespace OMA.S_mo_294274

open MeasureTheory
open scoped NNReal

noncomputable def convolve {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ ν : ProbabilityMeasure G) : ProbabilityMeasure G :=
  ⟨Measure.conv μ.toMeasure ν.toMeasure, inferInstance⟩

noncomputable def convPow {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : ProbabilityMeasure G) : ℕ → ProbabilityMeasure G
  | 0 => diracProba 0
  | n + 1 => convolve μ (convPow μ n)

def InfinitelyDivisible {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : ProbabilityMeasure G) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ν : ProbabilityMeasure G, convPow ν n = μ

def StronglyInfinitelyDivisible {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : ProbabilityMeasure G) : Prop :=
  InfinitelyDivisible μ ∧
    ∀ ν : ProbabilityMeasure G, (∃ n : ℕ, 0 < n ∧ convPow ν n = μ) → InfinitelyDivisible ν

theorem main :
    ∀ (G : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] (μ : ProbabilityMeasure G),
      StronglyInfinitelyDivisible μ →
      ∀ ν : ProbabilityMeasure G, (∃ n : ℕ, 0 < n ∧ convPow ν n = μ) →
        ∃ σ : ℝ≥0 → ProbabilityMeasure G,
          Continuous σ ∧ σ 0 = diracProba 0 ∧ σ 1 = ν ∧
            ∀ s t, σ (s + t) = convolve (σ s) (σ t) := by
  sorry

end OMA.S_mo_294274
