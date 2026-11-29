import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @k-sandhu
-- H2 := ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0
-- Proof: m.descFactorial 9 divides m!, and a prime p > m does not divide m!.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H2
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h2 : m.descFactorial 9 ∣ m.factorial :=
    Dvd.intro_left _ (Nat.factorial_mul_descFactorial (by omega))
  have h3 := (hp.dvd_factorial).1 (h.trans h2)
  omega
