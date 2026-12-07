import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R2.H3 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h2 m he
  · exact h1 m ho
