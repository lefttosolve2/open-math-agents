import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2.R1.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1.H2 := by
  intro p n L j hp hn hdiv hj0 hjL
  have hp2 : 2 ≤ p := hp.two_le
  have h1j : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj0
  rw [pow_one] at h1j
  have hm : 2 ≤ p ^ j := le_trans hp2 h1j
  have hL : L ≤ 2 * n := by
    have h1 : 0 < n + 1 := by omega
    have hle : p ^ L ≤ n + 1 := Nat.le_of_dvd h1 hdiv
    have h2 : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
    have h3 : L < 2 ^ L := Nat.lt_pow_self (by norm_num : 1 < (2:ℕ))
    omega
  have hjd : p ^ j ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow p hjL) hdiv
  have hm0 : 0 < p ^ j := Nat.pos_of_dvd_of_pos hjd (by omega)
  have hmod : n % p ^ j = p ^ j - 1 := by
    have hz : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hjd
    have hadd := Nat.add_mod n 1 (p ^ j)
    rw [Nat.mod_eq_of_lt (by omega : 1 < p ^ j)] at hadd
    rw [hadd] at hz
    have hd : p ^ j ∣ n % p ^ j + 1 := (Nat.dvd_iff_mod_eq_zero).2 hz
    have hle : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hlt : n % p ^ j < p ^ j := Nat.mod_lt n hm0
    omega
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [hmod]
  omega

