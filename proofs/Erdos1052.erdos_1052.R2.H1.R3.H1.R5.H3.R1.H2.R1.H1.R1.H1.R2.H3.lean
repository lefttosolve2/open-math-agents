import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro p a r hr ha hord
  letI : Fact r.Prime := ⟨hr⟩
  have hn : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at hord
    omega
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [hord] at hd
  have hsize := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd
  constructor
  · have hs : (2 * a).primeFactors.sup id ≤ 2 * a :=
      Finset.sup_le fun q hq => Nat.le_of_mem_primeFactors hq
    omega
  · obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]⟩
