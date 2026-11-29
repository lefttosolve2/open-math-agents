import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hlog : L ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hle : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    omega
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨hj.1, hj.2.trans hlog⟩, ?_⟩
    have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj.2).trans hdvd
    have hpj : 2 ≤ p ^ j := by
      have h1 : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj.1
      exact hp.two_le.trans h1
    obtain ⟨q, hq⟩ := hjdvd
    have hqpos : 1 ≤ q := by
      by_contra hq0
      have hqzero : q = 0 := by omega
      rw [hqzero, mul_zero] at hq
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
        have hmul : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
          conv_lhs => rw [← Nat.sub_add_cancel hqpos, mul_add, mul_one]
        omega
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at hcard
  omega
