import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @diesimones
-- H3 := ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →     2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr hr3 hdvd
  have := Fact.mk hr
  have : Fact (2 < r) := ⟨by omega⟩
  set s := a.factorization 2 with hs
  set m := ordCompl[2] a with hm
  have ham : 2 ^ s * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hx0 : (2 : ZMod r) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hxa : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  set y : ZMod r := (2 : ZMod r) ^ m with hy
  have hy0 : y ≠ 0 := pow_ne_zero _ hx0
  have hys : y ^ 2 ^ s = -1 := by
    rw [hy, ← pow_mul, mul_comm, ham, hxa]
  have hys1 : y ^ 2 ^ (s + 1) = 1 := by
    rw [pow_succ, pow_mul, hys]; norm_num
  have hord : orderOf y = 2 ^ (s + 1) :=
    orderOf_eq_prime_pow (by rw [hys]; exact ZMod.neg_one_ne_one) hys1
  have hdvd1 : 2 ^ (s + 1) ∣ r - 1 := by
    rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one hy0
  refine ⟨hdvd1, fun h7 => ?_⟩
  have hsq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr h7)
  have he : (2 : ZMod r) ^ (r / 2) = 1 := (ZMod.euler_criterion r hx0).mp hsq
  have hye : y ^ (r / 2) = 1 := by
    rw [hy, ← pow_mul, mul_comm, pow_mul, he, one_pow]
  have h2 : 2 ^ (s + 1) ∣ r / 2 := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hye
  have h22 : 2 ∣ r / 2 := (Dvd.intro_left _ rfl : 2 ∣ 2 ^ s * 2).trans (by rw [← pow_succ]; exact h2)
  omega
