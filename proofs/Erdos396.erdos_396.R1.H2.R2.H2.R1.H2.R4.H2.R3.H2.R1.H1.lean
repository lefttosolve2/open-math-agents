import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R3.H2.R1
-- Credit: @LK46DPA
-- H1 := ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 →     m.factorization p = (m / p).factorization p + 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1.H1 := by
  intro m p hp hpm hm0
  obtain ⟨k, rfl⟩ := hpm
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hm0
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero hk0,
    Finsupp.add_apply, hp.factorization_self, add_comm]

