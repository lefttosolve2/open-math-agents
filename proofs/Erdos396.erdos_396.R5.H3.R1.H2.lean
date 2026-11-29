import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

-- Step Erdos396.erdos_396.R5.H3.R1.H2
-- Credit: @heftystepon123-bit

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H2 := by
  rintro n p hp ⟨j, hj, hc⟩
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (show p ^ j ≤ n + n by have := Nat.mod_le n (p ^ j); omega)
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  by_contra h
  exact hpos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
