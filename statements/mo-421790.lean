import Mathlib

/-!
# Countably generated invariant σ-algebras and periodic points

Source [MathOverflow 421790](https://mathoverflow.net/questions/421790).
-/

namespace OMA.S_mo_421790

open MeasureTheory
open scoped Function

/-- The Borel sets that are exactly invariant under the preimage map of `T`. -/
abbrev invariantSigma {X : Type*} [MeasurableSpace X] (T : X → X) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ T ⁻¹' A = A
  measurableSet_empty := ⟨MeasurableSet.empty, Set.preimage_empty⟩
  measurableSet_compl _ h := ⟨h.1.compl, by rw [Set.preimage_compl, h.2]⟩
  measurableSet_iUnion _ h := ⟨MeasurableSet.iUnion (fun i ↦ (h i).1), by
    rw [Set.preimage_iUnion]
    congr 1
    funext i
    exact (h i).2⟩

/-- For a Borel probability-preserving map of a second-countable Hausdorff space, is the trace
of its invariant Borel σ-algebra countably generated on some Borel set of full measure if and
only if almost every point is periodic? Countable generation of the trace is exact. A conull
set can be shrunk to a Borel conull subset, which inherits countable generation of the trace.
A period of one includes fixed points. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (T : X → X) (μ : Measure X) [IsProbabilityMeasure μ],
      MeasurePreserving T μ μ →
        ((∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
          @MeasurableSpace.CountablyGenerated S ((invariantSigma T).comap Subtype.val)) ↔
          ∀ᵐ x ∂μ, ∃ n : ℕ, 0 < n ∧ (T^[n]) x = x) := by
  sorry

end OMA.S_mo_421790
