import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H1.R2
-- Credit: @josusanmartin
-- If q + 1 = 2 ^ k then 2 ^ a is congruent to 2 ^ (a mod k) modulo q, and 2 ^ (a mod k) + 1 lies strictly between 0 and q.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2.H1 := by
  intro q a hq hq3 h hdvd
  have hk := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  rw [h, mul_one] at hk
  set k := (q+1).factorization 2 with hkdef
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk
      simp at hk
      omega
    · exact h0
  have h1 : 2 ^ k ≡ 1 [MOD q] := by
    rw [hk]
    show (q + 1) % q = 1 % q
    simp
  have h2 : 2 ^ a ≡ 2 ^ (a % k) [MOD q] := by
    have e : 2 ^ a = 2 ^ (a % k) * (2 ^ k) ^ (a / k) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e]
    have := (h1.pow (a / k)).mul_left (2 ^ (a % k))
    simpa using this
  have h3 : q ∣ 2 ^ (a % k) + 1 :=
    (Nat.modEq_zero_iff_dvd).mp ((h2.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  have h4 := Nat.le_of_dvd (by positivity) h3
  have h5 : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by have := Nat.mod_lt a hk0; omega)
  have h6 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega
