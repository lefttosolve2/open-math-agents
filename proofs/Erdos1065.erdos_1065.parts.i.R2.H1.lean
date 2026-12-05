import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H1 := by
  refine ⟨3, ?_⟩
  show ∃ q k : ℕ, Nat.Prime 3 ∧ q.Prime ∧ 3 = 2 ^ k * q + 1
  exact ⟨2, 0, Nat.prime_three, Nat.prime_two, by norm_num⟩
