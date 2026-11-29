import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @diesimones
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hlt
  have hq : 0 < p ^ j := Nat.pow_pos hp.pos
  have hcarry : p ^ j ≤ n % p ^ j + n % p ^ j := by
    by_contra h
    push_neg at h
    have h1 : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      have := Nat.div_add_mod n (p ^ j)
      nlinarith
    omega
  have hle : p ^ j ≤ n + n := le_trans hcarry (by have := Nat.mod_le n (p ^ j); omega)
  have hfac : 1 ≤ (n.centralBinom).factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (lt_add_one _)]
    apply Finset.card_pos.mpr
    refine ⟨j, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hle)⟩, hcarry⟩
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr hfac
