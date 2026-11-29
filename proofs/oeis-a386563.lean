import OMAStatements.S_oeis_a386563
import Mathlib

open OMA.S_oeis_a386563

theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  unfold a
  have h : (n - 1) % 14 < 14 := Nat.mod_lt _ (by norm_num)
  generalize (n - 1) % 14 = r at h
  interval_cases r <;> decide
