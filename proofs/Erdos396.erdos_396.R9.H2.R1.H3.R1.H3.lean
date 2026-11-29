import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1.H3 := by
  intro n d hd
  have legendre (m : ℕ) :
      m.factorial.factorization 2 + (Nat.digits 2 m).sum = m := by
    have h := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
    have hv : m.factorial.factorization 2 = m - (Nat.digits 2 m).sum := by simpa using h
    rw [hv, Nat.sub_add_cancel (Nat.digit_sum_le 2 m)]
  constructor
  · have h := congrArg (fun a : ℕ => a.factorization 2) (Nat.factorial_mul_descFactorial hd)
    simp only [Nat.factorization_mul (Nat.factorial_ne_zero _)
      (Nat.descFactorial_pos.mpr hd).ne', Finsupp.add_apply] at h
    have := legendre n
    have := legendre (n - d)
    omega
  · have hf : Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
      simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
    have h := congrArg (fun a : ℕ => a.factorization 2) hf
    simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_pos n).ne'
      (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
      Nat.factorization_mul (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Nat.factorization_factorial_mul Nat.prime_two] at h
    have := legendre n
    omega
