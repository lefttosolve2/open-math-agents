import OMAStatements.S_mo_374305

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k hk h8
  interval_cases k
  · decide
  · decide
  · decide
  · norm_num [Nat.factorial]
  · norm_num [Nat.factorial]
  · have he : Nat.factorial 6 ^ 2 + 1 = 13 * 39877 := by decide
    rw [he, Nat.prime_mul_iff]
    norm_num
  · have he : Nat.factorial 7 ^ 2 + 1 = 101 * 251501 := by decide
    rw [he, Nat.prime_mul_iff]
    norm_num
  · have he : Nat.factorial 8 ^ 2 + 1 = 17 * 95629553 := by decide
    rw [he, Nat.prime_mul_iff]
    norm_num
