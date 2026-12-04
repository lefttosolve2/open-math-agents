import OMAStatements.S_mo_240464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra H
  push_neg at H
  obtain ⟨H1, H2⟩ := H
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * H2 - f * H1
  have hc : c * (e * h - f * g) = 0 := by linear_combination g * H2 - h * H1
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h2
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right h2
  apply h1
  rw [ha0, hc0]
  ring
