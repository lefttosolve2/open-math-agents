import OMAStatements.S_mse_4027368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4027368.main := by
  intro a b c hp α hα
  obtain ⟨p1, p2⟩ := abs_le.mp (hp 1 (by norm_num))
  obtain ⟨q1, q2⟩ := abs_le.mp (hp (-1) (by norm_num))
  obtain ⟨r1, r2⟩ := abs_le.mp (hp 0 (by norm_num))
  obtain ⟨ha1, ha2⟩ := abs_lt.mp hα
  rw [abs_le]
  rcases le_total α (1 / 2) with h | h <;> rcases le_total α 0 with h' | h' <;> rcases le_total α (-1 / 2) with h'' | h'' <;> constructor <;> nlinarith
