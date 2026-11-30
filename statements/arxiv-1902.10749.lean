import Mathlib

/-!
# Dissipation variation of a decreasing set evolution

Riccarda Rossi, Ulisse Stefanelli, and Marita Thomas,
*Rate-independent evolution of sets*, equation (2.9).
https://arxiv.org/abs/1902.10749

The dissipation of an inclusion is the Lebesgue volume removed, times a fixed
positive coefficient. For a decreasing measurable set evolution the variation
over all time partitions equals the dissipation between the two endpoints.
-/

namespace OMA.S_arxiv_1902_10749

open MeasureTheory
open scoped ENNReal

noncomputable def dissipation {d : ℕ} (a : ℝ≥0∞)
    (A B : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ := by
  classical
  exact if B ⊆ A then a * volume (A \ B) else ⊤

def Partition (t : ℝ) :=
  { p : ℕ × (ℕ → ℝ) //
    p.2 0 = 0 ∧ p.2 p.1 = t ∧ StrictMonoOn p.2 (Set.Iic p.1) }

theorem main : ∀ {d : ℕ} (a : ℝ≥0∞) (t : ℝ)
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin d))),
    0 < a → a < ⊤ → 0 ≤ t →
    (∀ s ∈ Set.Icc 0 t, MeasurableSet (Z s)) →
    AntitoneOn Z (Set.Icc 0 t) →
    (⨆ p : Partition t, ∑ j ∈ Finset.range p.1.1,
      dissipation a (Z (p.1.2 j)) (Z (p.1.2 (j + 1)))) =
        dissipation a (Z 0) (Z t) := by
  sorry

end OMA.S_arxiv_1902_10749
