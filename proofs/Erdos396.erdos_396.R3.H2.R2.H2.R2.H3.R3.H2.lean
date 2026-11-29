import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  have h : ∀ k ≤ 9, ¬ p ∣ m.descFactorial k := by
    intro k hk
    induction k with
    | zero => simpa using hp.not_dvd_one
    | succ k ih =>
      rw [Nat.descFactorial_succ]
      intro hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have hpos : 0 < m - k := by omega
        have := Nat.le_of_dvd hpos h1
        omega
      · exact ih (by omega) h2
  exact h 9 (le_refl 9)
