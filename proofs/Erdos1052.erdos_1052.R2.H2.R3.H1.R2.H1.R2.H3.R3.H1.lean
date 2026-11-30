import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H3.R3
-- Credit: @brunopjacob

/-! Modulo 3 a power `p ^ e` only depends on `p % 3`, and `2 ^ e` is `2` for odd `e` and `1` for
even `e` (because `4 = 1` modulo 3). So `1 + p ^ e` is `0`, `2`, `2` modulo 3 in the three cases. -/

namespace Erdos1052Mod3

lemma two_pow_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma two_pow_even (k : ℕ) : 2 ^ (k + k) % 3 = 1 := by
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

end Erdos1052Mod3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H1 := by
  intro p e
  have hpm : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  constructor
  · rintro ⟨hp, k, rfl⟩
    rw [hp, Erdos1052Mod3.two_pow_odd] at hpm
    generalize p ^ (2 * k + 1) = x at hpm ⊢
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [hp, one_pow] at hpm
      generalize p ^ e = x at hpm ⊢
      omega
    · rw [hp, Erdos1052Mod3.two_pow_even] at hpm
      generalize p ^ (k + k) = x at hpm ⊢
      omega
