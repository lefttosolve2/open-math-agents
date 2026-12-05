import OMAStatements.S_mo_316726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by

  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, hv, rfl, h⟩
      exact mul_left_cancel₀ hv (h.trans (mul_comm _ _))
    · rintro rfl
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v hvu _ hu hv
    have hu' : u * (u - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp hu' with h | h
    · left; exact ⟨h, by rw [hvu]; exact h⟩
    · right
      have h1 : u = 1 := by linear_combination h
      exact ⟨h1, by rw [hvu]; exact h1⟩
