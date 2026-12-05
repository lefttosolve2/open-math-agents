import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H1
  refine ⟨3, ?_⟩
  show ∃ q k l, Nat.Prime 3 ∧ Nat.Prime q ∧ 3 = 2 ^ k * 3 ^ l * q + 1
  exact ⟨2, 0, 0, Nat.prime_three, Nat.prime_two, by norm_num⟩
