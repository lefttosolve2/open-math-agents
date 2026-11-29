import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1
-- Credit: @dogaozden (Claude Opus 5.5)
-- 1 + q = 2^k; 2^m - 1 < q for 0 < m < k.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1
  intro q hq h1
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h1, mul_one] at hsplit
  generalize (1 + q).factorization 2 = k at hsplit ⊢
  haveI := Fact.mk hq
  have hq2 := hq.two_le
  have hk1 : k ≠ 0 := by
    rintro h0
    rw [h0, pow_zero] at hsplit
    omega
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero hk1)]
  constructor
  · have hc : ((2 ^ k : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) := by rw [hsplit]
    push_cast at hc
    simpa [ZMod.natCast_self] using hc
  · intro m hm hm0 heq
    have h' : ((2 ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast; exact heq
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    have hlt : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hm
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
    rcases Nat.lt_or_ge (2 ^ m) q with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at h'
      omega
    · have hqm : 2 ^ m = q := by omega
      have hev : 2 ∣ q := by
        rw [← hqm]
        exact dvd_pow_self 2 (by omega)
      have hq2' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hev
      have he : Even (2 ^ k) := (Nat.even_pow' hk1).mpr even_two
      rw [hsplit, ← hq2'] at he
      exact absurd he (by decide)
