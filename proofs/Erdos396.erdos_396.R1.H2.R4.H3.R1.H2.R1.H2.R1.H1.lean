import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1.H1 := by
  intro p m hp
  have legendre (n : ℕ) :
      (p - 1) * n.factorial.factorization p + (p.digits n).sum = n := by
    rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p n)]
  have hfac : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m
  have h := congrArg (fun n : ℕ => (p - 1) * n.factorization p) hfac
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero m)
    (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero m),
    Nat.factorization_mul (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m),
    Finsupp.add_apply, Nat.mul_add] at h
  have hm := legendre m
  have hdouble := legendre (2 * m)
  omega
