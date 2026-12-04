import OMAStatements.S_mo_444702
import Mathlib

-- A countable union is null iff each piece is null: MeasureTheory.measure_iUnion_null_iff.

theorem OMA.solution : type_of% @OMA.S_mo_444702.main := by
  intro X _ μ S
  exact MeasureTheory.measure_iUnion_null_iff.symm
