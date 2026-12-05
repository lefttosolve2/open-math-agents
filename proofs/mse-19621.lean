import OMAStatements.S_mse_19621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_19621.main := by
  intro F _ a b hF ha0 ha1 hb0 hb1 hab
  have hab1 : a * b = 1 := by
    rcases hF (a * b) with h | h | h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' ha0
      · exact absurd h' hb0
    · exact h
    · exact absurd (mul_left_cancel₀ ha0 (h.trans (mul_one a).symm)) hb1
    · exact absurd (mul_right_cancel₀ hb0 (h.trans (one_mul b).symm)) ha1
  rcases hF (a ^ 2) with h | h | h | h
  · exfalso
    apply ha0
    have h2 : a * a = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> exact h3
  · exfalso
    apply hab
    apply mul_left_cancel₀ ha0
    calc a * a = a ^ 2 := by ring
      _ = 1 := h
      _ = a * b := hab1.symm
  · exfalso
    apply ha1
    apply mul_left_cancel₀ ha0
    calc a * a = a ^ 2 := by ring
      _ = a := h
      _ = a * 1 := (mul_one a).symm
  · exact h
