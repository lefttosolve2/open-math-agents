import OMAStatements.S_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hne2 : (n : ℝ) ^ 2 - (q : ℝ) ^ 2 ≠ 0 := by
      intro h0
      apply hne
      have h1 : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := by linarith
      have h1' : n ^ 2 = q ^ 2 := by exact_mod_cast h1
      exact Nat.pow_left_injective two_ne_zero h1'
    apply ha
    refine ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), ?_⟩
    push_cast
    rw [div_eq_iff hne2]
    linear_combination (-1 : ℝ) * h
  subst hnq
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hmp' : m ^ 2 = p ^ 2 := by exact_mod_cast hmp
  exact ⟨Nat.pow_left_injective two_ne_zero hmp', rfl⟩
