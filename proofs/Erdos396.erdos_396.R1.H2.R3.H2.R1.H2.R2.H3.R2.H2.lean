import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2
-- Credit: @tjbanks
-- H2 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n

theorem oma_mod_half_le : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n := by
  intro n p j _ _ h
  have := Nat.mod_le n (p ^ j)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H2 :=
  oma_mod_half_le
