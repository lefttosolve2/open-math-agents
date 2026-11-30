import OMAStatements.S_mo_107981
import Mathlib

-- The algebraic identity is the rearrangement in Robert Israel's answer:
-- https://mathoverflow.net/questions/107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s
  unfold OMA.S_mo_107981.G
  by_cases h : q * s = 0
  · have h2 : 2 * q * s = 0 := by rw [mul_assoc, h, mul_zero]
    rw [h2, h]
    simp
  · field_simp
    ring
