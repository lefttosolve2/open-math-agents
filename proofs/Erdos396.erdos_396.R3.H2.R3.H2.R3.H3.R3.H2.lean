import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3
-- Credit: @rossallandahl
-- H2 := ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0

-- The falling factorial divides m factorial, and a prime above m does not divide m factorial.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3.H2 := by
  intro m p h9 hp hlt
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have h1 : p ∣ m.factorial := by
    rw [← Nat.factorial_mul_descFactorial h9]
    exact Dvd.dvd.mul_left hdvd _
  exact absurd ((hp.dvd_factorial).mp h1) (by omega)
