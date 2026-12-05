import OMAStatements.S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a hzero hrec
  have h : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [hrec, ih]
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      have hc : ((n : ℚ) + 1) * (Nat.centralBinom (n+1) : ℚ) =
          2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      field_simp
      nlinarith
  refine ⟨h, ?_⟩
  intro n
  exact ⟨Nat.centralBinom n, by simpa using h n⟩