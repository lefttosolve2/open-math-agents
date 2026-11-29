import OMAStatements.S_mo_279502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279502.main := by
  intro a c d ha hcd h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have ha' : a ≠ 0 := ha.ne'
  have e : (c * 1 + d) / (c + d) + (c * (-1) + d) / (c + d) - 2 * ((c * 0 + d) / (c + d)) = 0 := by
    field_simp
    ring
  rw [h0, h1, hm] at e
  have e2 : c / a = 0 := by
    have : c / a = (2 * (c * ((1 + 1) ^ 2 / (4 * a)) + d) - (c * (1 / a) + d))
        + (2 * (c * ((1 + -1) ^ 2 / (4 * a)) + d) - (c * (-1 / a) + d))
        - 2 * (2 * (c * ((1 + 0) ^ 2 / (4 * a)) + d) - (c * (0 / a) + d)) := by
      field_simp
      ring
    rw [this]; exact e
  rcases div_eq_zero_iff.mp e2 with h | h
  · exact h
  · exact absurd h ha'
