import Mathlib

/-!
# Total variation of a time marginal is bounded by path-space total variation

The first bound in MathOverflow answer 256010 to question 229755.
https://mathoverflow.net/a/256010
The continuous paths on [0,t] carry the Borel σ-algebra for the compact-open
topology. The two marginal laws are obtained by evaluating paths at t.
-/

namespace OMA.S_mo_229755

open MeasureTheory Set
open scoped ENNReal

noncomputable def tv {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ s : {s : Set X // MeasurableSet s}, ENNReal.ofReal |μ.real s.1 - ν.real s.1|

local instance {E : Type*} [TopologicalSpace E] (t : ℝ) :
    MeasurableSpace C(Icc (0 : ℝ) t, E) := borel _

theorem main :
    ∀ (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
      (t : ℝ) (ht : 0 ≤ t) (μ ν : Measure C(Icc (0 : ℝ) t, E)),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      tv (μ.map (fun ω => ω ⟨t, ht, le_rfl⟩))
        (ν.map (fun ω => ω ⟨t, ht, le_rfl⟩)) ≤ tv μ ν := by
  sorry

end OMA.S_mo_229755
