import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H2.R2.H1.R1.H1
-- Credit: @soumynona-dev
--
-- A prime divisor of 2^a + 1 is not congruent to 7 mod 8, so 8 does not
-- divide p + 1. An even exponent makes -1 a square; an odd exponent makes
-- -2 a square.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1.H1 := by
  intro a p hp hdvd
  by_cases ha0 : a = 0
  · have h2 : p ∣ 2 := by simpa [ha0] using hdvd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst hp2
    decide
  · have hodd : Odd (2 ^ a + 1) :=
      (Even.pow_of_ne_zero even_two ha0).add_one
    have hp2 : p ≠ 2 := by
      intro h
      have hd2 : 2 ∣ 2 ^ a + 1 := by simpa [h] using hdvd
      exact (Nat.not_even_iff_odd).mpr hodd (even_iff_two_dvd.mpr hd2)
    haveI : Fact p.Prime := ⟨hp⟩
    have hz : (2 : ZMod p) ^ a + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
    have hpow : (2 : ZMod p) ^ a = -1 := by linear_combination hz
    by_cases he : Even a
    · obtain ⟨k, hk⟩ := he
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(2 : ZMod p) ^ k, ?_⟩
        calc
          -1 = (2 : ZMod p) ^ a := hpow.symm
          _ = (2 : ZMod p) ^ (k + k) := by rw [hk]
          _ = (2 : ZMod p) ^ (2 * k) := by rw [← two_mul]
          _ = (2 : ZMod p) ^ (k * 2) := by rw [mul_comm]
          _ = (2 : ZMod p) ^ k * (2 : ZMod p) ^ k := by rw [pow_mul, pow_two]
      have h4 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff).mp hsq
      have hmod : p % 8 = 1 ∨ p % 8 = 5 := by
        have hmod2 : p % 2 = 1 := (Nat.odd_iff).mp (hp.odd_of_ne_two hp2)
        omega
      intro h8
      have hzero : (1 + p) % 8 = 0 := (Nat.dvd_iff_mod_eq_zero).mp h8
      have h7 : p % 8 = 7 := by omega
      rcases hmod with h | h <;> omega
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := ho
      have h2nz : (2 : ZMod p) ≠ 0 := by
        intro h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h))
      let s : ZMod p := (2 : ZMod p) ^ k
      have hs0 : s ≠ 0 := pow_ne_zero _ h2nz
      have heq : s ^ 2 * 2 = -1 := by
        calc
          s ^ 2 * 2 = ((2 : ZMod p) ^ k) ^ 2 * 2 := rfl
          _ = (2 : ZMod p) ^ (k * 2) * 2 := by rw [← pow_mul]
          _ = (2 : ZMod p) ^ (2 * k) * 2 := by rw [mul_comm k 2]
          _ = (2 : ZMod p) ^ (2 * k + 1) := by rw [← pow_succ]
          _ = (2 : ZMod p) ^ a := by rw [show 2 * k + 1 = a from hk.symm]
          _ = -1 := hpow
      have hneg : s ^ 2 * (-2) = 1 := by linear_combination -heq
      have hsq : IsSquare (-2 : ZMod p) := by
        refine ⟨s⁻¹, ?_⟩
        have hinv : (s⁻¹) ^ 2 = -2 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
          calc
            s ^ 2 * (s⁻¹) ^ 2 = (s * s⁻¹) ^ 2 := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hs0, one_pow]
            _ = s ^ 2 * (-2) := hneg.symm
        simpa [pow_two] using hinv.symm
      have h8m : p % 8 = 1 ∨ p % 8 = 3 :=
        (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
      intro h8
      have hzero : (1 + p) % 8 = 0 := (Nat.dvd_iff_mod_eq_zero).mp h8
      have h7 : p % 8 = 7 := by omega
      rcases h8m with h | h <;> omega
