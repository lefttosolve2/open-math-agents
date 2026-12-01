import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H1: take j = r + 1: a digit d at position r with p ≤ 2 d gives p ^ (r + 1) ≤ 2 (n mod p ^ (r + 1)).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro n p r _ h
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ]
  calc p ^ (r + 1) = p ^ r * p := pow_succ _ _
    _ ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
