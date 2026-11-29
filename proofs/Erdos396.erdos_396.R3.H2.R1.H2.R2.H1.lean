import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2
-- Credit: @orangesonly
-- For 1 ≤ j ≤ L, p ^ j divides n + 1, so n % p ^ j = p ^ j - 1 and p ^ j ≤ 2 * (p ^ j - 1);
-- moreover p ^ j ≤ p ^ L ≤ n + 1 ≤ 2 * n, so j ≤ Nat.log p (2 * n).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hp2 := hp.two_le
  have hL : p ^ L ≤ 2 * n := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
  have hsub : Finset.Icc 1 L ⊆ (Finset.Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hpj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    obtain ⟨c, hc⟩ := hjd
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · simp [h] at hc
      · exact h
    have hn' : n = p ^ j * (c - 1) + (p ^ j - 1) := by
      have : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, ?_⟩, ?_⟩
    · exact Nat.le_log_of_pow_le hp.one_lt ((Nat.pow_le_pow_right (by omega) hj.2).trans hL)
    · rw [hmod]; omega
  simpa using Finset.card_le_card hsub
