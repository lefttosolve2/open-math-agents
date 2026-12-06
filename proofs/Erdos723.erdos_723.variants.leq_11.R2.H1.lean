import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2
-- Credit: @gabriellignelli
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 11 → IsPrimePow n ∨ n = 6 ∨ n = 10

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n hn hu
  interval_cases n
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl ((isPrimePow_nat_iff 4).2 ⟨2, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl ((isPrimePow_nat_iff 8).2 ⟨2, 3, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).2 ⟨3, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))