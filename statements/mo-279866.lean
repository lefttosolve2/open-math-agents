import Mathlib

/-!
# Random sets and invariant extensions of Lebesgue measure

Source: https://mathoverflow.net/questions/279866
Credit: @bufoproover

Assuming the axiom of choice, is there a probability measure μ on the set of all
subsets of [0,1] and a translation-invariant extension λ of Lebesgue measure on
[0,1] such that, for every permutation π of [0,1] and every Lebesgue measurable
subset B of [0,1], for μ-almost every subset A of [0,1] the image π[A] is
λ-measurable and λ(π[A] ∩ B) = (1/2) λ(B)?

If not, what happens if translation invariance is dropped, the half-measure
identity is dropped, or both are dropped? The statement records the affirmative
existence claim for each choice of requirements, with separate witnesses allowed.

The interval includes both endpoints. The σ-algebra for μ is part of the
witness, not fixed to the coordinate product σ-algebra or its completion.
The σ-algebra for λ must contain all sets measurable for completed Lebesgue
measure on the interval, and λ must agree with that measure on those sets.
Translation invariance means that if a λ-measurable set and its ordinary real
translate both lie in the interval, the translate is λ-measurable and has the
same measure; there is no wraparound. The permutation need not be measurable,
and the μ-null exceptional set may depend on π and B.
-/

namespace OMA.S_mo_279866

open MeasureTheory

def IntervalTranslationInvariant {m : MeasurableSpace ↥unitInterval}
    (ν : @Measure ↥unitInterval m) : Prop :=
  ∀ (t : ℝ) (S : Set ↥unitInterval),
    @MeasurableSet _ m S →
    (∀ x ∈ S, (x : ℝ) + t ∈ unitInterval) →
    let T : Set ↥unitInterval := {y | ∃ x ∈ S, (x : ℝ) + t = (y : ℝ)}
    @MeasurableSet _ m T ∧ ν T = ν S

def HasRandomSetMeasures (invariant half : Prop) : Prop :=
  let leb : Measure ↥unitInterval := volume
  let lebMeasurable : Set ↥unitInterval → Prop := fun B => NullMeasurableSet B leb
  let lebValue : Set ↥unitInterval → ENNReal := fun B => leb.completion B
  ∃ (mμ : MeasurableSpace (Set ↥unitInterval)) (μ : @Measure _ mμ)
    (mν : MeasurableSpace ↥unitInterval) (ν : @Measure _ mν),
    @IsProbabilityMeasure _ mμ μ ∧
    (∀ B : Set ↥unitInterval, lebMeasurable B →
      @MeasurableSet _ mν B ∧ ν B = lebValue B) ∧
    (invariant → IntervalTranslationInvariant ν) ∧
    ∀ (π : Equiv.Perm ↥unitInterval) (B : Set ↥unitInterval),
      lebMeasurable B →
      ∀ᵐ A ∂μ,
        @MeasurableSet _ mν (π '' A) ∧
        (half → ν ((π '' A) ∩ B) = (1 / 2 : ENNReal) * ν B)

theorem main :
    HasRandomSetMeasures True True ∧
    HasRandomSetMeasures False True ∧
    HasRandomSetMeasures True False ∧
    HasRandomSetMeasures False False := by
  sorry

end OMA.S_mo_279866
