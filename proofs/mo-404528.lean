import OMAStatements.S_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  split_ifs with h
  · have hm : (a+b)%n = a+b := Nat.mod_eq_of_lt h
    rw [hm, Nat.cast_add]
    ring
  · have hnle : n ≤ a+b := by omega
    have hsmall : a+b-n < n := by omega
    have hm : (a+b)%n = a+b-n := by
      calc
        (a+b)%n = ((a+b-n)+n)%n := by rw [Nat.sub_add_cancel hnle]
        _ = (a+b-n)%n := Nat.add_mod_right _ _
        _ = a+b-n := Nat.mod_eq_of_lt hsmall
    rw [hm, Nat.cast_sub hnle, Nat.cast_add]
    field_simp
    <;> ring