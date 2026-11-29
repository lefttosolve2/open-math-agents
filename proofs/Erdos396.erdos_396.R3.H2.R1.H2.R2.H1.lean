import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2
-- Credit: @pawvazelk-arch

private lemma mod_of_dvd_succ {n P : ℕ} (hP : 0 < P) (h : P ∣ n + 1) : n % P = P - 1 := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => omega
  | succ c =>
    have hn : n = P * c + (P - 1) := by
      rw [Nat.mul_succ] at hc; omega
    rw [hn, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H1 := by
  intro p n L hp hn hdiv
  have hcard : L = (Finset.Icc 1 L).card := by simp
  rw [hcard]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdiv
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  have hle : p ^ j ≤ 2 * n := by
    have h1 : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hpj
    omega
  have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
  rw [Finset.mem_filter, Finset.mem_Icc, mod_of_dvd_succ hpos hpj]
  exact ⟨⟨hj.1, hlog⟩, by omega⟩
