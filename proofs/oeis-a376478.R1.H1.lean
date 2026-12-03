import OMAReductions.R_oeis_a376478_R1

theorem OMA.solution : OMA.R_oeis_a376478_R1.H1 := by
  intro k hk0 hev hsig
  rcases hev with ⟨m, rfl⟩
  have hm0 : 0 < m := by omega
  by_cases hm1 : m = 1
  · omega
  · by_cases hm2 : m = 2
    · subst hm2
      have : ArithmeticFunction.sigma 1 (2 + 2) = 7 := by decide
      omega
    · have hsub : ({1, 2, m, m + m} : Finset ℕ) ⊆ (m + m).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        rcases hd with rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact ⟨m, by ring⟩
        · exact ⟨2, by ring⟩
        · exact dvd_refl _
      have hsum : ∑ d ∈ ({1, 2, m, m + m} : Finset ℕ), d ≤ ArithmeticFunction.sigma 1 (m + m) := by
        rw [ArithmeticFunction.sigma_apply]
        simpa using Finset.sum_le_sum_of_subset hsub
      have hcalc : ∑ d ∈ ({1, 2, m, m + m} : Finset ℕ), d = 1 + 2 + m + (m + m) := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_singleton]
        ring
      omega
