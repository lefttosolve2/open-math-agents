import OMAStatements.S_mo_444702
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_444702.main := by
  intro X _ μ S
  constructor
  · intro h
    exact measure_iUnion_null h
  · intro h n
    norm_cast at *
    simp_all
