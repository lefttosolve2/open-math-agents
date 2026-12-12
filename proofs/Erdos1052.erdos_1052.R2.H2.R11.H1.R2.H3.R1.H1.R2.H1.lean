import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2
-- Credit: @phigrosgame
-- Take q = minFac ((2^p+1)/3); 9 does not divide 2^p+1, so q > 3. In ZMod q, 2^p = -1,
-- so the order of 2 is exactly 2p, and it divides q - 1.
namespace PhiA1052

theorem nine_not_dvd (p : ℕ) (hp : p.Prime) (h3 : 3 < p) : ¬ 9 ∣ 2 ^ p + 1 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3' : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have he : 2 ^ p = 64 ^ (p / 6) * 2 ^ (p % 6) := by
    rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have h64 : 64 ^ (p / 6) % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  intro hd
  rw [he] at hd
  generalize 64 ^ (p / 6) = x at hd h64
  rcases hr with hr | hr <;> rw [hr] at hd <;> norm_num at hd <;> omega

end PhiA1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2.H1 := by
  intro p hp h3
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3d : 3 ∣ 2 ^ p + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd
  obtain ⟨N, hN⟩ := h3d
  have h16 : 2 ^ 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  set q := N.minFac with hqdef
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqd : q ∣ 2 ^ p + 1 := hN ▸ dvd_mul_of_dvd_right hqN 3
  have hq3 : q ≠ 3 := by
    intro h
    apply PhiA1052.nine_not_dvd p hp h3
    rw [hN, show (9:ℕ) = 3 * 3 by norm_num]
    exact mul_dvd_mul_left 3 (h ▸ hqN)
  have hq2' : q ≠ 2 := by
    intro h
    rw [h] at hqd
    have := (Nat.dvd_add_right (dvd_pow_self 2 hp.ne_zero)).mp hqd
    norm_num at this
  have hq2 : 2 < q := by have := hq.two_le; omega
  have := Fact.mk hq
  have : Fact (2 < q) := ⟨hq2⟩
  have hx : (2 : ZMod q) ^ p = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    push_cast at h0
    linear_combination h0
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hord : orderOf (2 : ZMod q) ∣ 2 * p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hx]; norm_num
  have hnp : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one, hx] at h
    exact ZMod.neg_one_ne_one h
  have hd : orderOf (2 : ZMod q) = 2 * p := by
    by_cases hpd : p ∣ orderOf (2 : ZMod q)
    · obtain ⟨j, hj⟩ := hpd
      rw [hj, mul_comm 2 p] at hord
      have hj2 : j ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hp.pos hord
      have hjle := Nat.le_of_dvd (by norm_num) hj2
      interval_cases j
      · simp at hord; omega
      · rw [hj, mul_one] at hnp; exact absurd dvd_rfl hnp
      · rw [hj]; ring
    · have hc : (orderOf (2 : ZMod q)).Coprime p :=
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
      have h2 : orderOf (2 : ZMod q) ∣ 2 := hc.dvd_of_dvd_mul_right hord
      have h4 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
      have h30 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h4
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp h30)
      exact absurd this hq3
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hd] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨q, k, hq, ?_, ?_, hqd⟩
  · apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0, mul_zero] at hk
    omega
  · rw [show 2 * k * p = 2 * p * k by ring, ← hk]
    omega
