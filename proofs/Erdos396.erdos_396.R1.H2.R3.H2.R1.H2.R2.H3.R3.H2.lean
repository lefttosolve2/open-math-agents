import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R3
-- Credit: @ultimatechris
-- H2 := ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

namespace OMA.P_Erdos396_log

-- Past the binary logarithm the quotient is already zero.
lemma div_eq_zero_of_log_lt (n p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0 := by
  intro j h
  have hb : 1 < p := hp.one_lt
  have hy : 2 * n ≠ 0 := by omega
  have hlt : 2 * n < p ^ j := (Nat.log_lt_iff_lt_pow hb hy).mp h
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  exact (Nat.div_eq_zero_iff_lt hpj).mpr hlt

end OMA.P_Erdos396_log

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3.H2 := by
  intro n p hp hn j h
  exact OMA.P_Erdos396_log.div_eq_zero_of_log_lt n p hp hn j h

