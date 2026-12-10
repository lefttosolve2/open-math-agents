import OMAReductions.R_mo_336352_R1
theorem OMA.solution : OMA.R_mo_336352_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  refine ⟨1, 1, 2 * (k : ℤ) ^ 2 + 2 * k + 1, by norm_num, by norm_num, by positivity, ?_⟩
  push_cast
  ring
