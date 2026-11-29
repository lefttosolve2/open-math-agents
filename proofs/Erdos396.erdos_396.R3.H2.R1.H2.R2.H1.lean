import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H1 := by
  intro p n L hp hn hL
  have hsub :
      Finset.Icc 1 L ⊆
        (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hjL⟩ := hj
    set q := p ^ j
    have hpj_dvd : q ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hL
    have hpj_le : q ≤ n + 1 := Nat.le_of_dvd (by omega) hpj_dvd
    have hpj2 : 2 ≤ q := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
        _ ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
    have hj_log : j ≤ Nat.log p (2 * n) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ j ≤ 2 * n)
    have hmod_zero : (n + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hpj_dvd
    have hlt : n % q < q := Nat.mod_lt n (by omega)
    have hmod_eq : n % q = q - 1 := by
      by_contra hne
      have hlt2 : n % q + 1 < q := by omega
      have h1 : (n % q + 1) % q = n % q + 1 := Nat.mod_eq_of_lt hlt2
      have h2 : (n % q + 1) % q = (n + 1) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, hmod_zero] at h2
      exact Nat.succ_ne_zero _ h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_log⟩, by change q ≤ 2 * (n % q); omega⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard
  exact hcard
