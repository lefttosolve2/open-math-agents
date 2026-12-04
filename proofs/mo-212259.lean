import OMAStatements.S_mo_212259
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y h => ?_, ?_⟩
  · have : x - y ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring
  · simp
