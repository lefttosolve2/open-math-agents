import OMAStatements.S_mo_304469
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  rw [h.integral_comp' f, ← h.map_eq, MeasureTheory.Measure.map_apply φ.measurable MeasurableSet.univ,
    Set.preimage_univ]
