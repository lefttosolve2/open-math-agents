import OMAStatements.S_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hdiff : ((n : ℝ) ^ 2 - (q : ℝ) ^ 2) ≠ 0 := by
      intro hz
      have hsq : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := sub_eq_zero.mp hz
      have hsq' : n ^ 2 = q ^ 2 := by exact_mod_cast hsq
      have heq : n = q := by nlinarith
      exact hne heq
    have hrat : alpha = (((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2) : ℚ) := by
      push_cast
      have h1 : alpha * ((n : ℝ) ^ 2 - (q : ℝ) ^ 2) = (p : ℝ) ^ 2 - (m : ℝ) ^ 2 := by linarith
      exact (eq_div_iff hdiff).mpr h1
    exact ha ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), hrat.symm⟩
  subst hnq
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hmp' : m ^ 2 = p ^ 2 := by exact_mod_cast hmp
  exact ⟨by nlinarith, rfl⟩
