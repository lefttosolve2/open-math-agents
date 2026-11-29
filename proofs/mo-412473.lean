import OMAStatements.S_mo_412473
import Mathlib

open OMA.S_mo_412473

theorem OMA.solution : type_of% @OMA.S_mo_412473.main := by
  intro a b l hb hl ha
  simp only
  have key : b ^ 2 = (a + l) * (a ^ 2 - l * a + l ^ 2) := by linear_combination hb - hl
  have hx : (b / (a + l)) ^ 2 - a + l = l * (2 * l - a) / (a + l) := by
    rw [div_pow, key]; field_simp; ring
  have hy : (-3 * l ^ 2 * b / (a + l) ^ 2) ^ 2 = 9 * l ^ 4 * b ^ 2 / (a + l) ^ 4 := by
    field_simp
    ring
  rw [hx, hy, key]
  constructor
  · field_simp
    linear_combination (a + l) ^ 3 * hl
  · field_simp
    ring
