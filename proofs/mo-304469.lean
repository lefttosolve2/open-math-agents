import OMAStatements.S_mo_304469
import Mathlib

/-!
# Proof for mo-304469: Measure-preserving change of variables preserves averages

By `MeasureTheory.MeasurePreserving.integral_comp'`, `∫ x, f (φ x) ∂μ = ∫ x, f x ∂ν`.
Also `μ Set.univ = μ (φ ⁻¹' Set.univ) = ν Set.univ` via `hmp.measure_preimage`, so
their total measures match as well.
-/

open OMA.S_mo_304469

/-- Proof of `OMA.S_mo_304469.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hmp f
  have hint : ∫ x, f (φ x) ∂μ = ∫ x, f x ∂ν := hmp.integral_comp' f
  have huniv : μ Set.univ = ν Set.univ := by
    simpa using hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [hint, huniv]
