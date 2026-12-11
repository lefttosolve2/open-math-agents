import Mathlib

/-!
# When is the entropy of a σ-algebra finite?

Source: https://mathoverflow.net/questions/248389
Credit: @marcusbuffett
-/

namespace OMA.S_mo_248389

open scoped BigOperators

open MeasureTheory
open scoped ENNReal

/-- Countably generated Borel sub-sigma-algebras with measurable singletons
coincide with the Borel sigma-algebra. For a probability density, the
differential entropy is finite exactly when the density times its log is
Lebesgue integrable. -/
theorem main : ∀ (F G : MeasurableSpace ℝ),
    F ≤ borel ℝ → G ≤ borel ℝ →
    @MeasurableSpace.CountablyGenerated ℝ F →
    @MeasurableSpace.CountablyGenerated ℝ G →
    @MeasurableSingletonClass ℝ F → @MeasurableSingletonClass ℝ G →
    ∀ (f : ℝ → ℝ≥0∞), @Measurable ℝ ℝ≥0∞ (borel ℝ) _ f →
    (∫⁻ x, f x ∂volume) = 1 →
    F = borel ℝ ∧ G = borel ℝ ∧
      (Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
        Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume) := by sorry

end OMA.S_mo_248389
