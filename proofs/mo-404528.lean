import OMAStatements.S_mo_404528

open OMA.S_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  by_cases h : a + b < n
  · rw [if_pos h, Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hle : n ≤ a + b := Nat.le_of_not_gt h
    have hlt : a + b - n < n := by omega
    rw [if_neg h, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt,
      Nat.cast_sub hle]
    push_cast
    rw [sub_div, add_div, div_self hn0]
