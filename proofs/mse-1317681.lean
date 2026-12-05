import OMAStatements.S_mse_1317681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1317681.main := by
  intro a b ha hb h
  have h1 : b < a := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_left hc 4
    omega
  have h2 : a < b + 1 := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_left hc 4
    nlinarith [pow_pos hb 3, pow_pos hb 2]
  omega
