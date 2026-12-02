import OMAStatements.S_mse_4296125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4296125.main := by
  intro a b
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    have hb : b = 10 * a := by nlinarith
    have ha : (a - 4) * (a + 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp ha with h3 | h3
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> ring
