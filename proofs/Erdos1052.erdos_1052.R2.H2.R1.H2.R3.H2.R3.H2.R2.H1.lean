import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R2
-- Credit: @brunopjacob

/-! For an odd prime `p`, the power `p ^ e` is `1` modulo 4 when `e` is even (an odd square) or
when `p` is `1` modulo 4. Then `1 + p ^ e` is `2` modulo 4, twice an odd number. -/

namespace StepTwoAdicOne

lemma pow_mod_four (p e : ℕ) (hodd : p % 2 = 1) (h : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · have hk : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow] <;> norm_num
    have h4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
    rw [pow_add, Nat.mul_mod]
    rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num
  · rw [Nat.pow_mod, h, one_pow] <;> norm_num

end StepTwoAdicOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have h4 : p ^ e % 4 = 1 := StepTwoAdicOne.pow_mod_four p e hodd h
  generalize p ^ e = x at h4 ⊢
  obtain ⟨m, hm⟩ : ∃ m, 1 + x = 2 * m := ⟨(1 + x) / 2, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hmodd : ¬ 2 ∣ m := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmodd]
