import OMAStatements.S_mo_404528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    field_simp
  · have h1 : (a + b) % n = a + b - n := by
      have : a + b < 2 * n := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : n ≤ a + b := by omega
    push_cast [Nat.cast_sub this]
    field_simp
