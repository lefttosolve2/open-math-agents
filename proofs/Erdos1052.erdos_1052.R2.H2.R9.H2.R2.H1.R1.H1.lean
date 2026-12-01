import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R1.H1 := by
  intro p hp hp3 hc a hdvd
  have hk : 2 ^ ((1 + p).factorization 2) = 1 + p := by
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hc, mul_one] at this
    exact this
  set k := (1 + p).factorization 2 with hkdef
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | h
    · exfalso
      have h3 : (2 : ℕ) ^ k % 3 = 1 := by
        rw [hj, ← two_mul, pow_mul, Nat.pow_mod]
        norm_num
      omega
    · exact h
  haveI := Fact.mk hp
  have hp2 : 2 < p := by
    have := hp.two_le
    rcases Nat.eq_or_lt_of_le this with h | h
    · subst h; norm_num at hp3
    · exact h
  haveI : Fact (2 < p) := ⟨hp2⟩
  have h1 : (2 : ZMod p) ^ k = 1 := by
    have : ((2 ^ k : ℕ) : ZMod p) = ((1 + p : ℕ) : ZMod p) := by rw [hk]
    push_cast at this
    rw [this, ZMod.natCast_self, add_zero]
  have h2 : (2 : ZMod p) ^ a = -1 := by
    have : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have ho : orderOf (2 : ZMod p) ∣ k := orderOf_dvd_of_pow_eq_one h1
  have ho2 : orderOf (2 : ZMod p) ∣ a * 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul, h2]; norm_num)
  have hoo : Odd (orderOf (2 : ZMod p)) := hkodd.of_dvd_nat ho
  have hcop : Nat.Coprime (orderOf (2 : ZMod p)) 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hoo))
  have hoa : orderOf (2 : ZMod p) ∣ a := hcop.dvd_of_dvd_mul_right ho2
  have h3 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hoa
  rw [h2] at h3
  exact ZMod.neg_one_ne_one h3
