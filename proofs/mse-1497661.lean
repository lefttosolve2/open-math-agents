import OMAStatements.S_mse_1497661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1497661.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    first | (field_simp; ring1) | field_simp
