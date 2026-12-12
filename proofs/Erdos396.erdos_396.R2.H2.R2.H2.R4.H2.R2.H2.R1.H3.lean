import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1
-- Credit: @para1lel

-- Kummer supplies a carry in q + q. If no digit exceeds half the base,
-- doubling each successive block of low digits still fits in that block.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H3 := by
  intro p q hp hodd hd
  have h := hp.factorization_pos_of_dvd (Nat.centralBinom_pos q).ne' hd
  change 0 < ((2 * q).choose q).factorization p at h
  rw [Nat.factorization_choose hp (show q ≤ 2 * q by omega) (Nat.lt_succ_self _),
    show 2 * q - q = q by omega, Finset.card_pos] at h
  obtain ⟨i, hi⟩ := h
  have carry := (Finset.mem_filter.mp hi).2
  by_contra! small
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hodd.ne'
  have fits (s : ℕ) : 2 * (q % p ^ s) < p ^ s := by
    induction s with
    | zero => simp [Nat.mod_one]
    | succ s ih =>
      have digit : 2 * (q / p ^ s % p) + 1 ≤ p := by
        have := small s
        omega
      rw [pow_succ, Nat.mod_mul]
      linarith [Nat.mul_le_mul_left (p ^ s) digit]
  exact (not_lt_of_ge carry) (by simpa only [two_mul] using fits i)

