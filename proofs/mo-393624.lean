import OMAStatements.S_mo_393624

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_393624.main := by
  constructor
  · exact ⟨9, 10, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro n hn a b c ha hb hc heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have hnat : a ^ n + b ^ n = c ^ n := by
      have : ((a ^ n + b ^ n : ℕ) : ℤ) = ((c ^ n : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rcases hn with rfl | rfl
    · exact fermatLastTheoremThree a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) hnat
    · exact fermatLastTheoremFour a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) hnat
