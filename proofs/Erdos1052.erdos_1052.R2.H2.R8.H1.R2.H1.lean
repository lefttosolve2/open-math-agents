import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2.H1 := by
  intro a p hp hd
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · omega
  have h : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    grind
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by rw [← pow_add, ← hk, h]⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2 ^ (k + 1), ?_⟩
      rw [← pow_add]
      have e : k + 1 + (k + 1) = a + 1 := by omega
      rw [e, pow_succ, h]
      norm_num
    have := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    omega
