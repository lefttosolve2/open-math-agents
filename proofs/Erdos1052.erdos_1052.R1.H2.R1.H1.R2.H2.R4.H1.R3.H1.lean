import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H1.R3.H1: for an odd prime p, p ^ e ≡ 1 (mod 4)
-- when e is even or p ≡ 1 (mod 4), so 1 + p ^ e is twice an odd number; when e is odd and
-- p ≡ 3 (mod 4), p ^ e ≡ 3 (mod 4) and 4 ∣ 1 + p ^ e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H1 := by
  intro p e hp hp2
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
  have hpos : 1 + p ^ e ≠ 0 := by positivity
  have sq1 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]; rcases hp4 with h | h <;> rw [h]
  constructor
  · intro h
    have hm : p ^ e % 4 = 1 := by
      rcases h with ⟨k, hk⟩ | h
      · subst hk; rw [show k + k = 2 * k by ring, pow_mul, Nat.pow_mod, sq1]; simp
      · rw [Nat.pow_mod, h]; simp
    have h2 : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
    have hk : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
    rw [h2, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hk]
  · rintro ⟨⟨k, hk⟩, h3⟩
    have hm : p ^ e % 4 = 3 := by
      subst hk
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq1, h3]
      simp
    have h4 : 2 ^ 2 ∣ 1 + p ^ e := Nat.dvd_of_mod_eq_zero (by norm_num; omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos).1 h4
