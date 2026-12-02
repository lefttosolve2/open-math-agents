import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro p n L hp hn hdiv
  classical
  by_cases hL0 : L = 0
  · simp [hL0]
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
  have hp2 : 2 ≤ p := hp.two_le
  have hpow_ge : ∀ t, t ≤ p ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : t + 1 ≤ p ^ t + 1 := Nat.add_le_add_right ih 1
      have h2 : p ^ t + 1 ≤ p ^ t + p ^ t :=
        Nat.add_le_add_left (Nat.one_le_pow t p hp.pos) _
      have h3 : p ^ t + p ^ t = 2 * p ^ t := by ring
      have h4 : 2 * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right _ hp2
      have h5 : p * p ^ t = p ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) (le_trans h4 (le_of_eq h5))))
  have hmem : ∀ j, 1 ≤ j → j ≤ L →
      j ∈ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj1 hjL
    have hdvd : p ^ j ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow p hjL) hdiv
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have hmod : n % p ^ j = p ^ j - 1 := by
      set q := (n + 1) / p ^ j
      have hq : 1 ≤ q := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)]
        simpa [Nat.one_mul] using hle
      have hn1 : n + 1 = p ^ j * q := (Nat.mul_div_cancel' hdvd).symm
      have hsplit : n = p ^ j * (q - 1) + (p ^ j - 1) := by
        have hmul : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
          calc
            p ^ j * q = p ^ j * ((q - 1) + 1) := by
              rw [Nat.sub_add_cancel hq]
            _ = p ^ j * (q - 1) + p ^ j * 1 := Nat.mul_add _ _ _
            _ = p ^ j * (q - 1) + p ^ j := by rw [Nat.mul_one]
        have hsum : n + 1 = p ^ j * (q - 1) + p ^ j := by rw [hn1, hmul]
        calc
          n = (n + 1) - 1 := by rw [Nat.add_sub_cancel]
          _ = p ^ j * (q - 1) + p ^ j - 1 := by rw [hsum]
          _ = p ^ j * (q - 1) + (p ^ j - 1) :=
            Nat.add_sub_assoc (Nat.one_le_pow _ _ hp.pos) _
      have hlt : p ^ j - 1 < p ^ j := by
        have : 0 < p ^ j := Nat.pow_pos hp.pos
        omega
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hlt
    have hbig : p ^ j ≤ 2 * (n % p ^ j) := by
      rw [hmod]
      have hpj : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      have : 2 ≤ p ^ j := le_trans hp2 (by simpa [Nat.pow_one] using hpj)
      omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, ?_⟩, hbig⟩
    have : j ≤ n + 1 := le_trans (hpow_ge j) hle
    omega
  have hsub : Icc 1 L ⊆ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    exact hmem j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hcard : (Icc 1 L).card = L := by
    rw [Nat.card_Icc]
    omega
  exact hcard.symm ▸ card_le_card hsub
