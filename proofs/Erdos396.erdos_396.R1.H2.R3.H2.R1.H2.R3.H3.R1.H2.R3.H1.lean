import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hdiv hne
  have : Fact p.Prime := ⟨hp⟩
  have hq : m / p ≠ 0 := by
    have hm : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv
    exact (Nat.div_pos hm hp.pos).ne'
  conv_lhs => rw [(Nat.mul_div_cancel' hdiv).symm]
  rw [padicValNat.mul hp.ne_zero hq, padicValNat_self]
  omega
