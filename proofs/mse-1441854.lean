import OMAStatements.S_mse_1441854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1441854.main := by
  intro x
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  · rintro (h | h) <;> nlinarith
