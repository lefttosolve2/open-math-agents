import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1
-- Credit: @rossallandahl
-- H1 := ∀ p m : ℕ, p.Prime → 0 < m → p ∣ m → m.factorization p = (m / p).factorization p + 1

-- Write m = p * q with q nonzero: the exponent of p in p * q is one more than in q.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro p m hp hm hdvd
  obtain ⟨q, rfl⟩ := hdvd
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hm
  rw [Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hq]
  simp [hp.factorization_self, add_comm]
