import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1

/-! This is Kummer's theorem as stated in Mathlib (Nat.factorization_choose'): the p-adic valuation of C(2n,n) = C(n+n,n) equals the number of j in [1, log_p(2n)] with p^j at most 2(n mod p^j). So the inequality holds with equality. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p n hp
  have hb : Nat.log p (n + n) < Nat.log p (2 * n) + 1 := by rw [two_mul]; exact Nat.lt_succ_self _
  have h := Nat.factorization_choose' (k := n) hp hb
  have hc : Nat.centralBinom n = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc, h, Finset.Ico_add_one_right_eq_Icc]
  apply le_of_eq
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [two_mul]
