import OMAStatements.S_mo_304469
import Mathlib

open OMA.S_mo_304469


theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hφ f
  have hu : ν Set.univ = μ Set.univ := by
    rw [← hφ.map_eq, MeasureTheory.Measure.map_apply φ.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [hφ.integral_comp φ.measurableEmbedding f, hu]
