import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2
-- Credit: @diesimones
-- H1 := 

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p q r hp hp2 hr hd
  have hF : Fact p.Prime := ⟨hp⟩
  have hqr : (q : ZMod p) ^ r = -1 := by
    have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  obtain ⟨s, rfl⟩ := hr
  have hsq : IsSquare (-1 : ZMod p) := ⟨(q : ZMod p) ^ s, by rw [← hqr, ← pow_add]⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

