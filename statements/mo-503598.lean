import Mathlib
/-! # Consistency of a measure witnessing a strengthening of Freiling’s axiom of symmetry
https://mathoverflow.net/questions/503598

An incompatible subset in dimensions one and two: interval normalization, translation invariance, cylinder descent, and the measurability clause of Cavalieri (including infinite section measures). Coordinates are ordered with the section parameter first. -/
namespace OMA.S_mo_503598
open Set MeasureTheory
open scoped ENNReal
theorem main : ¬ ∃ (m : MeasurableSpace ℝ) (p : MeasurableSpace (ℝ × ℝ)) (μ : @Measure ℝ m),
  (∀ a b : ℝ, @MeasurableSet ℝ m (Ico a b) ∧ μ (Ico a b) = ENNReal.ofReal (b-a)) ∧
  (∀ a : ℝ, μ (Ici a) = ⊤) ∧
  (∀ (s : Set ℝ), @MeasurableSet ℝ m s → ∀ t : ℝ, μ ((fun x => x+t) '' s) = μ s) ∧
  @MeasurableSet _ p (univ ×ˢ Ici (1:ℝ)) ∧
  (∀ s : Set ℝ, @MeasurableSet _ p (s ×ˢ Ico (0:ℝ) 1) → @MeasurableSet _ m s) ∧
  (∀ X Y : Set (ℝ × ℝ), @MeasurableSet _ p X →
    (∀ x : ℝ, @MeasurableSet _ m {y | (x,y) ∈ X} ∧ @MeasurableSet _ m {y | (x,y) ∈ Y} ∧ μ {y | (x,y) ∈ X} = μ {y | (x,y) ∈ Y}) → @MeasurableSet _ p Y) ∧
  (∀ a : ℝ, @MeasurableSet _ m (Ici a)) := by sorry
end OMA.S_mo_503598
