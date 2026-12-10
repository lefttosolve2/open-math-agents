import OMAStatements.S_oeis_a191993

theorem OMA.solution : type_of% @OMA.S_oeis_a191993.main := by
  intro t
  have h1 := congr_arg ((↑) : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ (t + 1))
  have h2 := congr_arg ((↑) : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ (t + 2))
  push_cast at h1 h2
  simp [OMA.S_oeis_a191993.a, pow_add]
  grind
