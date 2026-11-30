import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3

/- Modular arithmetic for the existing H1, for all natural bases and exponents.
   The odd-exponent calculation follows the sibling H2 proof by @dogaozden,
   blob ab8cabd9ac8480fdfa3430b654f4e2c8ba1a3811, at main
   8f25765fb90e6a449159638d3082a1cd62b03583.
   The residue-one and even-exponent cases include exponent zero. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, k, hk⟩
    have hp2 : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hp] <;> norm_num
    have heven : p ^ (2 * k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod, hp2, one_pow] <;> norm_num
    have hodd : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, heven, hp] <;> norm_num
    rw [hk]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro h hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    rcases h with hp | ⟨hp, k, hk⟩
    · have hpow : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow] <;> norm_num
      omega
    · have he : e = 2 * k := by omega
      have hp2 : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod, hp] <;> norm_num
      have heven : p ^ (2 * k) % 3 = 1 := by
        rw [pow_mul, Nat.pow_mod, hp2, one_pow] <;> norm_num
      rw [he] at hzero
      omega
