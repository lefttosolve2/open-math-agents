import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @AdrianNO1
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj h
  haveI := Fact.mk hp
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hr : p ^ j ≤ 2 * (n % p ^ j) := by
    by_contra hc
    rw [not_le] at hc
    have : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 := by
      rw [Nat.div_lt_iff_lt_mul hP]
      nlinarith
    omega
  have hle : p ^ j ≤ 2 * n := by
    have := Nat.mod_le n (p ^ j)
    omega
  have hjl : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
  rw [Nat.centralBinom_eq_two_mul_choose]
  apply dvd_of_one_le_padicValNat
  rw [padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self (Nat.log p (2 * n)))]
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj, by omega⟩, ?_⟩
  have : 2 * n - n = n := by omega
  rw [this]
  omega

