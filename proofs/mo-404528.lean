import OMAStatements.S_mo_404528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    rw [add_div]
  · have h2 : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.cast_sub (by omega)]
    push_cast
    field_simp
