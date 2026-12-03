import OMAStatements.S_mo_240464
import Mathlib

open OMA.S_mo_240464


theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push Not at hc
  obtain ⟨k1, k2⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * k2 - f * k1
  have hc' : c * (e * h - f * g) = 0 := by linear_combination -h * k1 + g * k2
  have ha0 := (mul_eq_zero.1 ha).resolve_right h2
  have hc0 := (mul_eq_zero.1 hc').resolve_right h2
  apply h1; rw [ha0, hc0]; ring
