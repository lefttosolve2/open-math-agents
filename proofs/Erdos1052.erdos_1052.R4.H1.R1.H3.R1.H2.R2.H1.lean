import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

theorem OMAn_ord (p q e : ℕ) (_hp : p.Prime) (h : p ∣ 1 + q ^ e) :
    orderOf (q : ZMod p) ∣ 2 * e := by
  apply orderOf_dvd_of_pow_eq_one
  have h0 : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  have h1 : (q : ZMod p) ^ e = -1 := by linear_combination h0
  rw [mul_comm, pow_mul, h1]
  norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2.H1 := by
  intro p q e hp h
  exact OMAn_ord p q e hp h
