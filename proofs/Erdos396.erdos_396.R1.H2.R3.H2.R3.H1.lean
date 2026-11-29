import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3
-- Credit: @ChristFollower873461
-- H1 := ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →     L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H1 := by
  intro p n L hp hn hd
  rw [show L = (Finset.Icc 1 L).card by simp] at ⊢
  apply Finset.card_le_card
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have hit := (Nat.pow_dvd_pow p hi).trans hd
  have hle := Nat.le_of_dvd (by omega : 0 < n+1) hit
  have rem := Nat.mod_add_mod n (p^j) 1
  rw [Nat.mod_eq_zero_of_dvd hit] at rem
  have hlt := Nat.mod_lt n (pow_pos hp.pos j)
  have two := hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos lo)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr (by omega)⟩,?_⟩
  by_contra! h
  rw [Nat.mod_eq_of_lt (by omega : n % p^j + 1 < p^j)] at rem
  omega

