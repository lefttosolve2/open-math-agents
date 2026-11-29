import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2
-- Credit: @diesimones
-- H1 := ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r → 2 ^ (padicValNat 2 r + 1) ∣ p - 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro p q r hp hp2 hd
  have hF : Fact p.Prime := ⟨hp⟩
  have hF2 : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hqr : (q : ZMod p) ^ r = -1 := by
    have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hqr
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rw [hr, pow_zero] at hqr
      exact ZMod.neg_one_ne_one hqr.symm
    · rw [zero_pow hr.ne'] at hqr
      have : (1 : ZMod p) = 0 := by linear_combination hqr
      exact one_ne_zero this
  rw [← Nat.factorization_def r Nat.prime_two]
  set s := r.factorization 2 with hs
  set m := ordCompl[2] r with hm
  have ham : 2 ^ s * m = r := Nat.ordProj_mul_ordCompl_eq_self r 2
  set y : ZMod p := (q : ZMod p) ^ m with hy
  have hy0 : y ≠ 0 := pow_ne_zero _ hq0
  have hys : y ^ 2 ^ s = -1 := by
    rw [hy, ← pow_mul, mul_comm, ham, hqr]
  have hys1 : y ^ 2 ^ (s + 1) = 1 := by
    rw [pow_succ, pow_mul, hys]; norm_num
  have hord : orderOf y = 2 ^ (s + 1) :=
    orderOf_eq_prime_pow (by rw [hys]; exact ZMod.neg_one_ne_one) hys1
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hy0

