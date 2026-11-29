import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2
-- Credit: @weed1231
-- If p ^ L divides n + 1 then n is p ^ j - 1 modulo p ^ j for every j ≤ L, so each of the
-- positions 1, ..., L carries, and all of them lie below Nat.log p (2 * n).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hpow_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
  have hlog : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjL.trans hlog⟩, ?_⟩
    have hpj : 2 ≤ p ^ j :=
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    obtain ⟨c, hc⟩ := (pow_dvd_pow p hjL).trans hdvd
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hc
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    have hsucc := Nat.mul_succ (p ^ j) d
    have hn' : n = p ^ j * d + (p ^ j - 1) := by omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn', Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
