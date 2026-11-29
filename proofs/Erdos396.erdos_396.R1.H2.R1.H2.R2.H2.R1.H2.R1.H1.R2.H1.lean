import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @jaredwilder
-- H1 := ∀ x p : ℕ, p ∣ x → p ≤ 2 * (x / p) → p ^ 2 ≤ 2 * x

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hd hle
  by_cases hp0 : p = 0
  · subst p
    simp
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left k hp] at hle
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left p hle
