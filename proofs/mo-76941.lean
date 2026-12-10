import OMAStatements.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    by_contra hodd
    have := h (n - 1) (by omega)
    have e : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [e] at this
    omega
  · intro he i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have e : i + 1 = n := by omega
      rw [e, Nat.mod_self]
      omega
