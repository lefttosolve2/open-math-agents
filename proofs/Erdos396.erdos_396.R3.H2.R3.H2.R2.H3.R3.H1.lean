import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @al3j4ndr079
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom
--
-- Proof: by Nat.add_div, (n + n) / p ^ j exceeds 2 * (n / p ^ j) only if p ^ j ≤ 2 * (n % p ^ j), i.e. n + n
-- carries at position j; Kummer then gives v_p(C(2n, n)) ≥ 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hlt
  have hP : 0 < p ^ j := pow_pos hp.pos j
  rw [two_mul n, Nat.add_div hP] at hlt
  have hcond : p ^ j ≤ n % p ^ j + n % p ^ j := by
    by_contra h
    rw [if_neg h] at hlt
    generalize n / p ^ j = x at hlt
    omega
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  have hjlog : j ≤ Nat.log p (n + n) :=
    Nat.le_log_of_pow_le hp.one_lt (hcond.trans (Nat.add_le_add (Nat.mod_le n _) (Nat.mod_le n _)))
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, hcond⟩⟩
