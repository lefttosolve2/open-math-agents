import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

/-!
# H2: `1 + p ^ e` is divisible by four

If `p % 4 = 3` and `e` is odd then `p ^ e ≡ 3 (mod 4)`, hence `4 ∣ 1 + p ^ e` and the
two-part is at least two.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H2 := by
  intro p e hp _hp2 h3 he
  have hnine : (3 : ZMod 4) ^ 2 = 1 := by decide
  have hodd : ∀ e : ℕ, Odd e → (3 : ZMod 4) ^ e = 3 := by
    intro e he
    obtain ⟨k, hk⟩ := he
    subst hk
    rw [pow_succ, pow_mul, hnine, one_pow, one_mul]
  have hp4 : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
  have hpe : (p : ZMod 4) ^ e = 3 := by
    rw [hp4, h3]
    exact hodd e he
  have hdvd : 4 ∣ 1 + p ^ e := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hpe]
    decide
  have hn0 : 1 + p ^ e ≠ 0 := by positivity
  have h24 : (2 : ℕ) ^ 2 = 4 := by norm_num
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp (by rw [h24]; exact hdvd)
