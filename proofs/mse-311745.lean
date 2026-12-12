import OMAStatements.S_mse_311745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311745.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    first | (field_simp; ring) | field_simp
