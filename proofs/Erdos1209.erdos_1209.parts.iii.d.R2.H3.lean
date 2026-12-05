import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H3 := by
  rintro ⟨n, K, hK, hsq⟩
  refine ⟨n, hK.mono ?_⟩
  intro k hk
  rw [Set.mem_setOf_eq, Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  exact hsq k hk x hx (by rwa [sq])
