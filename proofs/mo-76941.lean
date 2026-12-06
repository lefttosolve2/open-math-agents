import OMAStatements.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hlast := h (n - 1) (by omega)
    have hadd : n - 1 + 1 = n := by omega
    rw [hadd, Nat.mod_self] at hlast
    omega
  · intro heven i hi
    by_cases hlt : i + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
