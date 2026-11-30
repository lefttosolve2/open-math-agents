import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2

/- For 1 ≤ j ≤ v_p(n - i), write n = i + p^j q; then ⌊2n/p^j⌋ - 2⌊n/p^j⌋ = ⌊2i/p^j⌋, which is ⌊2i/p⌋ at j = 1
and 0 for j ≥ 2 because 2i < 2p ≤ p^2. Splitting the sum at v gives the identity. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2.H1 := by
  intro p k n i hp hkp hik hkn hdvd
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  have hin : i ≤ n := by omega
  have hni : 0 < n - i := by omega
  have hv1 : 1 ≤ padicValNat p (n - i) := one_le_padicValNat_of_dvd hni.ne' hdvd
  have hvL : padicValNat p (n - i) ≤ Nat.log p (2 * n) := by
    have h1 : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p (n - i) ≤ 2 * n := (Nat.le_of_dvd hni h1).trans (by omega)
    exact Nat.le_log_of_pow_le hp1 h2
  have key : ∀ j, 1 ≤ j → j ≤ padicValNat p (n - i) →
      (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * i) / p ^ j := by
    intro j hj1 hjv
    have hd : p ^ j ∣ n - i := (pow_dvd_pow p hjv).trans pow_padicValNat_dvd
    obtain ⟨q, hq⟩ := hd
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have hip : i < p ^ j := lt_of_lt_of_le (by omega : i < p) (Nat.le_self_pow (by omega : j ≠ 0) p)
    have hn : n = i + p ^ j * q := by rw [← Nat.sub_add_cancel hin, hq, add_comm]
    have e1 : (2 * n) / p ^ j = (2 * i) / p ^ j + 2 * q := by
      rw [hn, show 2 * (i + p ^ j * q) = 2 * i + p ^ j * (2 * q) by ring, Nat.add_mul_div_left _ _ hpj]
    have e2 : n / p ^ j = q := by
      rw [hn, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hip, zero_add]
    rw [e1, e2, Nat.add_sub_cancel]
  have hU : Finset.Icc 1 (Nat.log p (2 * n)) =
      Finset.Icc 1 (padicValNat p (n - i)) ∪ Finset.Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hD : Disjoint (Finset.Icc 1 (padicValNat p (n - i)))
      (Finset.Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n))) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hU, Finset.sum_union hD]
  congr 1
  rw [Finset.sum_eq_single 1]
  · rw [key 1 le_rfl hv1, pow_one]
  · intro j hj hj1
    simp only [Finset.mem_Icc] at hj
    rw [key j hj.1 hj.2]
    apply Nat.div_eq_of_lt
    have h2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : 2 * i < p ^ 2 := by rw [pow_two]; nlinarith
    omega
  · intro h; exfalso; apply h; simp only [Finset.mem_Icc]; omega
