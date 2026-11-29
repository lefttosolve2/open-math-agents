import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4

-- Step Erdos396.erdos_396.R1.H2.R4.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R4
-- Credit: @rudyschnare-tech
-- If p ^ r divides m + j with 0 < j and 2 j <= p, then for 1 <= s <= r we have
-- m = -j modulo p ^ s, so m % p ^ s = p ^ s - j, and 2 (p ^ s - j) >= p ^ s since p ^ s >= p >= 2 j.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H2 := by
  intro m j p r hp hj hjp hdvd s hs hsr
  have hps : p ^ s ∣ m + j := (pow_dvd_pow p hsr).trans hdvd
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have hge : p ≤ p ^ s := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  have hlt : m % p ^ s < p ^ s := Nat.mod_lt _ hpos
  have h1 : (m + j) % p ^ s = 0 := Nat.mod_eq_zero_of_dvd hps
  have hjx : j % p ^ s = j := Nat.mod_eq_of_lt (by omega)
  have h0 : (m % p ^ s + j) % p ^ s = 0 := by
    rw [← hjx, ← Nat.add_mod]
    exact h1
  clear hjx h1 hps hdvd
  generalize hX : p ^ s = X at hpos hge hlt h0 ⊢
  generalize hM : m % X = M at hlt h0 ⊢
  have key : M + j = X := by
    rcases Nat.lt_or_ge (M + j) X with hlt' | hge'
    · rw [Nat.mod_eq_of_lt hlt'] at h0
      omega
    · have h2 : (M + j) % X = M + j - X := by
        rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
      rw [h2] at h0
      omega
  omega
