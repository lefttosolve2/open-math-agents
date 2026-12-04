import OMAStatements.S_mo_425189
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n hn t
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
