import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro q r hq hr ho ⟨j, hit⟩
  have period := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  have pos := Nat.totient_pos.mpr hr.pos
  refine ⟨r.totient + j - 1, ?_⟩
  have shift : 2*q-2 = 2*(q-1) := by omega
  rw [shift, ← Nat.mul_assoc, ← pow_succ, show r.totient + j - 1 + 1 = r.totient + j by omega,
    pow_add]
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.trans _ (Nat.modEq_zero_iff_dvd.mpr hit)
  simpa only [one_mul] using (((period.mul_right (2^j)).mul_right (q-1)).add_right 1)
