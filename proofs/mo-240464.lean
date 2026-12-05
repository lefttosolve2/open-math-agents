import OMAStatements.S_mo_240464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push_neg at hc
  obtain ⟨hag, hah⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * hah - f * hag
  have hcz : c * (e * h - f * g) = 0 := by linear_combination g * hah - h * hag
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · exact absurd h h2
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcz with h | h
    · exact h
    · exact absurd h h2
  apply h1
  rw [ha0, hc0]
  ring
