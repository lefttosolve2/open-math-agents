import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

-- Original proof: @Oceanswave; shortened by @P46V using Codex.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H2 := by
  rintro n p hp ⟨j, hj1, hcarry⟩
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom, two_mul]
  rw [Nat.factorization_choose' (b := Nat.log p (n + n) + j + 1) hp (by omega)]
  refine Finset.card_pos.mpr ⟨j, ?_⟩
  simp <;> omega
