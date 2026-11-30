import OMAReductions.R_oeis_a181715_R1

theorem OMA.solution : OMA.R_oeis_a181715_R1.H2 := by
  intro p hp hp3 hN
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hf : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2
  have hdvd : p ∣ 2 ^ (p - 1) * (p - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hp.one_le]
    rw [hf, ZMod.natCast_self]
    ring
  rcases hN.eq_one_or_self_of_dvd p hdvd with h | h
  · exact hp.one_lt.ne' h
  · have h4 : 2 ≤ 2 ^ (p - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 * (p - 1) ≤ 2 ^ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ h4
    omega
