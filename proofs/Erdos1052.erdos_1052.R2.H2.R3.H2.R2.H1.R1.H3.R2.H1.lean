import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

/-!
Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3.R2.H1. For an odd prime `p`, if `e` is even
(then `p ^ e` is an odd square, `≡ 1 mod 4`) or `p ≡ 1 (mod 4)`, then `1 + p ^ e ≡ 2 (mod 4)`,
so `1 + p ^ e = 2 * m` with `m` odd and the exponent of `2` in it is exactly `1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h1
    · have hsq : p * p % 4 = 1 := by
        have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h with h | h <;> rw [Nat.mul_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, sq, hsq, one_pow]
      norm_num
    · rw [Nat.pow_mod, h1, one_pow]
      norm_num
  have h4 : (1 + p ^ e) % 4 = 2 := by omega
  have hm : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hmodd : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  have hm0 : (1 + p ^ e) / 2 ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmodd]
