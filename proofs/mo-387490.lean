import OMAStatements.S_mo_387490
import Mathlib

open OMA.S_mo_387490 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_387490.main := by
  intro a
  simp only [integral_dirac, sub_self, mul_zero, Real.exp_zero,
    Set.range_const, csInf_singleton]