import Mathlib

/-!
# Does zero drift force exact returns for a real random walk?

MathOverflow question 235570, https://mathoverflow.net/questions/235570.
This is the real-valued case in the update, using the return criterion from
the question: the sum of the probabilities of returning exactly to zero at
positive times is infinite. The increments are integrable and i.i.d.
-/

namespace OMA.S_mo_235570

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : ℕ → Ω → ℝ), (∀ i, Measurable (σ i)) → iIndepFun σ P →
    (∀ i, IdentDistrib (σ i) (σ 0) P P) → Integrable (σ 0) P →
    (∫ ω, σ 0 ω ∂P) = 0 →
    (∑' n : ℕ, P {ω | (∑ i ∈ Finset.range (n + 1), σ i ω) = 0}) = ⊤ := by
  sorry

end OMA.S_mo_235570
