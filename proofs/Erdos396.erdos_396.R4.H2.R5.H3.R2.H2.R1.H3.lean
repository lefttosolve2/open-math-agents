import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1.H3 := by
  intro p q hp h
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    show (2 * q).choose q = (q + q).choose q from by rw [show 2 * q = q + q from by omega],
    padicValNat_choose' (p := p) (n := q) (k := q) (b := Nat.log p (q + q) + 2)
      (by omega)]
  refine Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, ?_⟩)
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨le_refl 1, by omega⟩, ?_⟩
  simpa [pow_one, Nat.two_mul] using h
