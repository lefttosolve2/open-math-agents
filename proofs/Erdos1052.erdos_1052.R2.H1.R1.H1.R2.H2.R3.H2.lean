import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3
-- Credit: @huddster2000
-- H2 := ∀ a : ℕ, 4 ≤ a → 1 < ordCompl[2] a →     5 ≤ a ∧ 3 ≤ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)

-- uses note #259829
-- Proof idea (as in note #259829): with d = 2 ^ v2(a) and odd part m ≥ 3, a ≥ 3d; for x = 2 ^ d ≥ 2,
-- 3 * (x + 1) ≤ x ^ 3 + 1 ≤ 2 ^ a + 1. The case a = 4 has odd part 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro a ha hm
  have ha4 : a ≠ 4 := by
    rintro rfl
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.ordCompl_self_pow Nat.prime_two] at hm
    omega
  refine ⟨by omega, ?_⟩
  have hodd := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
  have hm3 : 3 ≤ ordCompl[2] a := by omega
  have he : 2 ^ a.factorization 2 * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  set d := 2 ^ a.factorization 2 with hd
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  have h3d : d * 3 ≤ a := by nlinarith
  have hpow : (2 ^ d) ^ 3 ≤ 2 ^ a := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) h3d
  have hx : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  set x := 2 ^ d
  nlinarith [Nat.mul_le_mul hx hx]
