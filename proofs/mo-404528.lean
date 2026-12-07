import OMAStatements.S_mo_404528

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, add_div]
  · push_neg at h
    have hlt : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
    rw [hmod, Nat.cast_sub h, Nat.cast_add]
    field_simp [hn']
