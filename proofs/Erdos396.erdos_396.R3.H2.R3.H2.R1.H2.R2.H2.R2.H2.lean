import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro p a n hp ha
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · exact Nat.zero_le _
  have hp1 := hp.one_lt
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Nat.le_of_dvd one_pos ha
      have := Nat.one_lt_pow ha0.ne' hp1; omega
    · exact h
  have hlog : a ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1
    ((Nat.le_of_dvd (by omega) ha).trans (by omega))
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  have hsub : Finset.Ico 1 (a + 1) ⊆ (Finset.Ico 1 (Nat.log p (n + n)).succ).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hi1, by omega⟩, ?_⟩
    have hq : 2 ≤ p ^ i := (Nat.one_lt_pow (by omega) hp1)
    have hd : p ^ i ∣ n + 1 := (pow_dvd_pow p (by omega)).trans ha
    have h1 := Nat.div_add_mod n (p ^ i)
    have h2 := Nat.mod_lt n (show 0 < p ^ i by omega)
    have h3 : p ^ i ∣ n % p ^ i + 1 :=
      (Nat.dvd_add_right (dvd_mul_right (p ^ i) (n / p ^ i))).1 (by rw [← add_assoc, h1]; exact hd)
    have := Nat.le_of_dvd (Nat.succ_pos _) h3
    omega
  have := Finset.card_le_card hsub
  simpa using this
