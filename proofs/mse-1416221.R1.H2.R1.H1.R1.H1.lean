import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1.H1 := by
  intro h q hq hq2 hdvd
  have hm_eq : mersenne q = 2 ^ q - 1 := rfl
  have h2q : 4 ≤ 2 ^ q := by
    have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq1 : q - 1 + 1 = q := by omega
  have hpow : 2 * 2 ^ (q - 1) = 2 ^ q := by
    rw [mul_comm, ← pow_succ, hq1]
  have hexp : mersenne q - 1 = 2 * (2 ^ (q - 1) - 1) := by
    rw [hm_eq]
    have : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    omega
  have hval : 3 ^ (mersenne q - 1) = 9 ^ (2 ^ (q - 1) - 1) := by
    rw [hexp, pow_mul]
    norm_num
  have hdvd' : 2 ^ q - 1 ∣ 9 ^ (2 ^ (q - 1) - 1) - 1 := by
    rwa [hval, hm_eq] at hdvd
  have hpos : 1 ≤ 9 ^ (2 ^ (q - 1) - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hmod : 9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 := by
    obtain ⟨t, ht⟩ := hdvd'
    have h1 : 9 ^ (2 ^ (q - 1) - 1) = 1 + (2 ^ q - 1) * t := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact h q hq hq2 hmod
