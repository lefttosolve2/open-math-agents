import OMAStatements.S_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d hε hε2 h1 h2 h3 h4
  have h1' := (abs_le.mp h1).2
  have h4' := (abs_le.mp h4).2
  have hlow : (1 - ε) * (1 - ε) ≤ (a * c) * (b * d) := by
    apply mul_le_mul <;> nlinarith
  have habs : |(a * d) * (b * c)| ≤ ε * ε := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) hε
  have hrel : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  have hhigh : (a * c) * (b * d) ≤ ε * ε := by
    rw [hrel]
    exact le_trans (le_abs_self _) habs
  nlinarith [sq_nonneg (ε - 1 / 2)]