import OMAReductions.R_Erdos279_erdos_279_R1

theorem OMA.solution : OMA.R_Erdos279_erdos_279_R1.H1 := by
  intro h k hk
  obtain ⟨b, N, hb⟩ := h k hk
  refine ⟨fun p => b p % p, N, fun p hp => Nat.mod_lt _ hp.pos, ?_⟩
  intro n hn
  obtain ⟨p, hp, hkp, hmod⟩ := hb n hn
  refine ⟨p, n / p, ?_, hp, ?_⟩
  · exact (Nat.le_div_iff_mul_le hp.pos).2 hkp
  · show n = b p % p + n / p * p
    rw [← hmod]
    exact (Nat.mod_add_div' n p).symm
