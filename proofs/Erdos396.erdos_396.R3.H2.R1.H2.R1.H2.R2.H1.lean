import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p hp
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n)
      (lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_add_one (2 * n)))]
  have e : 2 * n - n = n := by omega
  rw [e]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [two_mul]
