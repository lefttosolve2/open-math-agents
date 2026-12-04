import OMAStatements.S_mo_304469
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  have hu : μ Set.univ = ν Set.univ := by
    rw [← h.map_eq, Measure.map_apply φ.measurable MeasurableSet.univ]
    rfl
  rw [h.integral_comp' f, hu]
