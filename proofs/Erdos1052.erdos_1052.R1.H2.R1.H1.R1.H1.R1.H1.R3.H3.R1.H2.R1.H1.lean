import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H1 (Euler-Lucas: prime divisors of Fermat numbers are 1 mod 2^(r+1))
-- Credit: @dogaozden (Claude Opus 5.5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H1
  intro r q hq hd
  haveI := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : (2:ℕ) ∣ 2 ^ (2 ^ r) := dvd_pow_self 2 (by positivity)
    have := (Nat.dvd_add_right h2).mp hd
    norm_num at this
  haveI : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hz : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod q) = 0 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hneg : (2 : ZMod q) ^ (2 ^ r) = -1 := by
    push_cast at hz
    linear_combination hz
  have hord : orderOf (2 : ZMod q) = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hneg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hneg]; norm_num
  rw [← hord]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow (by positivity), eq_comm, neg_eq_zero] at hneg
  exact one_ne_zero hneg
