import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R2.H3.R1
-- Credit: @zanperko
-- A base-p digit at position r that is at least p / 2 forces the carry condition at j = r + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2_H3_R1.H1 := by
  intro p n _ hr
  obtain ⟨r, hr⟩ := hr
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ]
  calc p ^ (r + 1) = p ^ r * p := pow_succ _ _
    _ ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := Nat.mul_left_comm _ _ _
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
