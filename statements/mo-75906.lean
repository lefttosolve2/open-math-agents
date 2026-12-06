import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
Source: https://mathoverflow.net/questions/75906

For the binary space partition take μ to be volume, C a leaf, and B j
axis-aligned boxes enclosing selected nodes (including leaves as needed).
Choose box j with probability a j * μ (B j), normalized to sum to one,
and draw uniformly in that box. Route the point to its actual leaf.
Across the leaf, every box enclosing it contributes a constant density.
Use their sum as the guaranteed density and divide by the actual mixture
density at the point to get the acceptance probability. This recycles
proposals across leaves and corrects the bias from partially overlapping
boxes. The last formula gives the exact per-trial mass for every measurable
part of the leaf. Retain the first requested number of accepted hits per
leaf. Positive-volume leaves with positive coverage fill almost surely
under independent trials. Weights can favor small leaves.
-/
namespace OMA.S_mo_75906
open MeasureTheory Finset Set
open scoped ENNReal NNReal

noncomputable def density {X : Type*} {m : ℕ} (B : Fin m → Set X)
    (a : Fin m → ℝ≥0) (x : X) : ℝ≥0 := by
  classical
  exact ∑ j, (B j).indicator (fun _ => a j) x

noncomputable def cover {X : Type*} {m : ℕ} (B : Fin m → Set X)
    (a : Fin m → ℝ≥0) (C : Set X) : ℝ≥0 := by
  classical
  exact ∑ j, if C ⊆ B j then a j else 0

theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (B : Fin m → Set X) (hB : ∀ j, MeasurableSet (B j)) (a : Fin m → ℝ≥0)
    (C : Set X) (hC : MeasurableSet C),
    (∀ x ∈ C, cover B a C / density B a x ≤ 1) ∧
    (∀ A, MeasurableSet A →
      (μ.withDensity (fun x => (density B a x : ℝ≥0∞))) A =
        ∑ j, (a j : ℝ≥0∞) * μ (A ∩ B j)) ∧
    (∀ A, MeasurableSet A →
      (∫⁻ x in A ∩ C, ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞)
        ∂μ.withDensity (fun x => (density B a x : ℝ≥0∞))) =
          (cover B a C : ℝ≥0∞) * μ (A ∩ C)) := by
  sorry
end OMA.S_mo_75906
