import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @jaredwilder
-- H1 := ∀ x p : ℕ, 0 < p → p ∣ x → (p ≤ 2 * (x / p) ↔ p ^ 2 ≤ 2 * x)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hd
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left k hp]
  constructor
  · intro h
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left p h
  · intro h
    apply Nat.le_of_mul_le_mul_left (c := p) ?_ hp
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h
