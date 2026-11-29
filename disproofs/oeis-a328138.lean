import OMAStatements.S_oeis_a328138

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328138.main) := by
  intro h
  have hne : {k : ℕ | 0 < k ∧ ((k : ℤ) ^ 2 ≡ 1 - (k : ℤ) [ZMOD (2 : ℤ)])}.Nonempty :=
    (h 2 (by omega)).nonempty
  rcases hne with ⟨k, _, hk⟩
  rw [Int.ModEq] at hk
  have hsq : ((k : ℤ) ^ 2) % 2 = (k : ℤ) % 2 := by
    rw [sq, Int.mul_emod]
    have hmod : (k : ℤ) % 2 = 0 ∨ (k : ℤ) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  omega
