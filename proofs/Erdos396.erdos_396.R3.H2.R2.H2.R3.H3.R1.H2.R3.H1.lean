import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3.H1 := by
  intro p a n hp hn h
  have h2n : 2 * n ≠ 0 := by omega
  have ha_log : a ≤ Nat.log p (2 * n) := by
    rw [Nat.le_log_iff_pow_le hp.one_lt h2n]
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hkey : ∀ j, 1 ≤ j → j ≤ a → p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj1 hj2
    have hm : 0 < p ^ j := pow_pos hp.pos j
    have hdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj2).trans h
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hh := Nat.div_add_mod n (p ^ j)
      have h2 : n + 1 = p ^ j * (n / p ^ j) + (n % p ^ j + 1) := by linear_combination -hh
      rw [h2] at hdvd
      have hd : p ^ j ∣ n % p ^ j + 1 :=
        (Nat.dvd_add_right (Nat.dvd_mul_right (p ^ j) (n / p ^ j))).mp hdvd
      have hle : n % p ^ j + 1 ≤ p ^ j := Nat.lt_iff_add_one_le.mp (Nat.mod_lt n hm)
      have hge := Nat.le_of_dvd (Nat.succ_pos _) hd
      omega
    have hpj : 2 ≤ p ^ j := by
      have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      rw [pow_one] at h1
      have hp2 := hp.two_le
      omega
    rw [hmod]
    omega
  have hsub : Finset.Icc 1 a ⊆ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1, by omega⟩, hkey j hj.1 hj.2⟩
  have hcard : (Finset.Icc 1 a).card = a := by rw [Nat.card_Icc]; omega
  calc a = (Finset.Icc 1 a).card := hcard.symm
    _ ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Finset.card_le_card hsub

