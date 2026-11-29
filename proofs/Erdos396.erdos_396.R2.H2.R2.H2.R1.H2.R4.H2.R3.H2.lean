import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R3.H2
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H2 := by
  rintro p q hp ⟨j, hj, h⟩
  refine ⟨j, hj, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hP : 0 < p ^ j := pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have h1 : 2 * q = 2 * (q % p ^ j) + p ^ j * (2 * (q / p ^ j)) := by
    have := Nat.mod_add_div q (p ^ j)
    linarith
  have h2 : (2 * q) / p ^ j = 2 * (q / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlt, zero_add]
  omega
