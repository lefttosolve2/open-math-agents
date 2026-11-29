import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H1.R2
-- Credit: @josusanmartin
-- If p = 2 ^ m - 1 with p = 1 mod 3 then m is odd, so 2 ^ a = -1 mod p would give 1 = (2 ^ m) ^ a = (2 ^ a) ^ m = -1 mod p, forcing p = 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2.H1 := by
  intro p a hp h3 hm hd
  generalize (p + 1).log2 = m at hm
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | h
    · exfalso
      have : (2 : ℕ) ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
      omega
    · exact h
  haveI : Fact p.Prime := ⟨hp⟩
  have e1 : ((2 : ℕ) : ZMod p) ^ m = 1 := by
    have : ((p + 1 : ℕ) : ZMod p) = ((2 ^ m : ℕ) : ZMod p) := by rw [hm]
    push_cast at this
    rw [ZMod.natCast_self, zero_add] at this
    exact_mod_cast this.symm
  have e2 : ((2 : ℕ) : ZMod p) ^ a = -1 := by
    have : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this ⊢
    linear_combination this
  have e3 : ((2 : ℕ) : ZMod p) ^ (a * m) = 1 := by rw [mul_comm, pow_mul, e1, one_pow]
  rw [pow_mul, e2, hodd.neg_one_pow] at e3
  have e4 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast; linear_combination -e3
  rw [ZMod.natCast_eq_zero_iff] at e4
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e4
  omega
