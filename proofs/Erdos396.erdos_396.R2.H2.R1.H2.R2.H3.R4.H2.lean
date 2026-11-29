import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R4.H2
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4.H2 := by
  intro p m i hp hi hdvd hlt hle
  refine ⟨1, ?_⟩
  obtain ⟨t, rfl⟩ := hdvd
  have hp0 : 0 < p := hp.pos
  have ht : t < p := by
    by_contra h
    rw [not_lt] at h
    have h1 : p * p ≤ p * t := Nat.mul_le_mul_left p h
    nlinarith
  have h1 : (p * t + i) / p ^ 1 = t := by
    rw [pow_one, Nat.add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hi, zero_add]
  rw [h1, Nat.mod_eq_of_lt ht]
  have h2 : p + 1 ≤ 2 * t := by
    by_contra h
    rw [not_le] at h
    nlinarith
  omega
