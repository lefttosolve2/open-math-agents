import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  constructor
  · intro h
    have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    have hsq : (2 * (n / 2)) ^ 2 + 1 = 4 * ((n / 2) ^ 2) + 1 := by ring
    rw [hsq]
    omega
  · intro h
    have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn]
    have hsq : (2 * (n / 2) + 1) ^ 2 + 1 = 4 * ((n / 2) ^ 2 + n / 2) + 2 := by ring
    rw [hsq]
    omega
