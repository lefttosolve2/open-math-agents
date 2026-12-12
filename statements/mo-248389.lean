import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finiteness and restriction of the proposed differential entropy

Source: https://mathoverflow.net/questions/248389
Credit: MathOverflow question and its measurability discussion, @siddsg7.

Keep the same log density as in the question. Finite means a finite
Lebesgue integral, so both signs must be integrable. There is a tail
criterion: sum the probabilities of absolute log density at least
1, 2, 3, ... . The sum is finite exactly when the entropy is finite.
The convention at zero density does not affect the probability.

A restriction requires measurability of the information variable for
the smaller field. Whenever it is measurable, both integrability and
the integral are unchanged. This part works for arbitrary sigma fields
and arbitrary probability spaces. In particular, the suggested formula
cannot detect a strict gain along a filtration on which it is defined.
For a countably generated subfield of the real Borel sets with measurable
singletons, the subfield is already the whole Borel field.
-/

namespace OMA.S_mo_248389
open MeasureTheory
open scoped ENNReal

noncomputable def info (f : ℝ → ℝ≥0∞) (x : ℝ) := -Real.log (f x).toReal

noncomputable def tails (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (volume.withDensity f) {x | (n:ℝ) + 1 ≤ |info f x|}

def Claim : Prop :=
  (∀ (G : MeasurableSpace ℝ), G ≤ borel ℝ →
    @MeasurableSpace.CountablyGenerated ℝ G →
    @MeasurableSingletonClass ℝ G → G = borel ℝ) ∧
  (∀ (α : Type) (F G : MeasurableSpace α) (h : G ≤ F)
    (μ : @Measure α F) (g : α → ℝ), @Measurable α ℝ G _ g →
    (Integrable g (μ.trim h) ↔ Integrable g μ) ∧
    (∫ x, g x ∂μ.trim h) = ∫ x, g x ∂μ) ∧
  (∀ f : ℝ → ℝ≥0∞, Measurable f → (∫⁻ x, f x ∂volume) = 1 →
    (Integrable (info f) (volume.withDensity f) ↔ tails f < ∞) ∧
    (Integrable (info f) (volume.withDensity f) ↔
      Integrable (fun x => (f x).toReal * Real.log (f x).toReal) volume))

theorem main : Claim := by
  sorry

end OMA.S_mo_248389
