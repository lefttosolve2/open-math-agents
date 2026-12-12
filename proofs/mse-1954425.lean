import OMAStatements.S_mse_1954425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1954425.main := by
  intro x h0 h1 h2
  have h3 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h4 : 1 + x ≠ 0 := by
    intro h
    apply h2
    linarith
  have hn : x / (1 - x) + (1 + x) / x = 1 / (x * (1 - x)) := by
    first | (field_simp; ring) | field_simp
  have hd : (1 - x) / x + x / (1 + x) = 1 / (x * (1 + x)) := by
    first | (field_simp; ring) | field_simp
  rw [hn, hd]
  first | (field_simp; ring) | field_simp
