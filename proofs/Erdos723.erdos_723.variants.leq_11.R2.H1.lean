import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 hn
  interval_cases n
  · exact Or.inl ⟨2, 1, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inl ⟨3, 1, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inl ⟨2, 2, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inl ⟨5, 1, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨7, 1, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inl ⟨2, 3, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inl ⟨3, 2, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨11, 1, by norm_num [← Nat.prime_iff], by norm_num, by norm_num⟩
