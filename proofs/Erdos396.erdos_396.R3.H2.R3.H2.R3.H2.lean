import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3.H2 := by
  intro p n L hp hn hL
  have hsub :
      Finset.Ico 1 (L + 1) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hj1, hjL⟩ := hj
    set q := p ^ j
    have hpj_dvd : q ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hL
    have hpj_le : q ≤ n + 1 := Nat.le_of_dvd (by omega) hpj_dvd
    have hpj2 : 2 ≤ q := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
        _ ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
    have hj_lt : j < 2 * n + 1 := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      have h2 : 2 ^ j ≤ q := Nat.pow_le_pow_left hp.two_le j
      omega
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
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩, by change q ≤ 2 * (n % q); omega⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ico, add_tsub_cancel_right] at hcard
  exact hcard
