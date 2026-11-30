import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R3
-- Credit: @brunopjacob

/-! The exponent of 3 in a product of nonzero numbers is the sum of the exponents of 3 in the
factors. Every factor `1 + p ^ e p` with `p % 3 = 2` and `e p` odd is divisible by 3 (because
`2 ^ odd = 2` modulo 3), so it contributes at least one. -/

namespace Erdos1052ThreeAdic

lemma three_dvd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpm : p ^ (2 * k + 1) % 3 = (p % 3) ^ (2 * k + 1) % 3 := Nat.pow_mod p _ 3
  have h2 : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [hp, h2] at hpm
  generalize p ^ (2 * k + 1) = x at hpm ⊢
  omega

end Erdos1052ThreeAdic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (hne p hp)).mp
      (Erdos1052ThreeAdic.three_dvd p (e p) h.1 h.2)
  · exact Nat.zero_le _
