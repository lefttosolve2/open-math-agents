import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have parity : (n % 4) % 2 = n % 2 := by omega
  have square : (n ^ 2 + 1) % 4 = ((n % 4 * (n % 4)) % 4 + 1 % 4) % 4 := by
    rw [pow_two, Nat.add_mod, Nat.mul_mod]
  have residues : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [square, ← parity]
  rcases residues with h | h | h | h <;> rw [h] <;> decide
