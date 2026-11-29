import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R2.H3
-- Credit: @drdedge

/-!
If `p ^ L ∣ n + 1` with `0 < n` and `p` prime, then for every `j ∈ Icc 1 L` we have `p ^ j ∣ n + 1`,
so `n % p ^ j = p ^ j - 1` and `p ^ j ≤ 2 * (n % p ^ j)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2.H3 := by
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm
    · exact hpos
  have hpj_ge2 : 2 ≤ p ^ j :=
    hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
  have hdecomp : n = (p ^ j - 1) + p ^ j * (m - 1) := by
    have hmul : p ^ j * m = p ^ j * (m - 1) + p ^ j := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      ring
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega
