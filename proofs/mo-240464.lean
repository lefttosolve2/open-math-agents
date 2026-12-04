import OMAStatements.S_mo_240464
import Mathlib

-- Problem: mo-240464, two nonzero 2 x 2 determinants force one of two mixed minors to be nonzero
-- Upstream: formal-conjectures statements/mo-240464.lean:0 (declaration OMA.S_mo_240464.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: if both mixed minors vanish then a (eh - fg) = 0 = c (eh - fg), so a = c = 0 and ad - bc = 0.

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push_neg at hc
  obtain ⟨h3, h4⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * h4 - f * h3
  have hcc : c * (e * h - f * g) = 0 := by linear_combination (-h) * h3 + g * h4
  have a0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h2
  have c0 : c = 0 := (mul_eq_zero.mp hcc).resolve_right h2
  apply h1
  rw [a0, c0]
  ring
