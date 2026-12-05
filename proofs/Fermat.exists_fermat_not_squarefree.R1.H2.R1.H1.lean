import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, -, -, hp, hdvd, hsq⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, ?_, ?_⟩
  · unfold Nat.fermatNumber
    exact hdvd
  · rw [Nat.add_sub_cancel]
    have hmk : m * 2 ^ (n + 1) ∣ m * 2 ^ (n + 2) := ⟨2, by ring⟩
    exact hsq.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hmk)
