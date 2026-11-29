import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H2
  intro m p _ hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rw [Finset.mem_range] at hi
  have := Nat.le_of_dvd (by omega) hd
  omega
