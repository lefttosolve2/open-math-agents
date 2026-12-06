import OMAStatements.S_mse_1697145

open OMA.S_mse_1697145

private lemma mod_covering (j p m r q : ℕ)
    (hp_dvd : p ∣ 140100870)
    (hpow : 2 ^ m % p = 1)
    (hrem : (78557 * 2 ^ r + 1) % p = 0) :
    p ∣ coefficient j * 2 ^ (m * q + r) + 1 := by
  have h1 : 140100870 * j ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_dvd j)
  have hc : coefficient j ≡ 78557 [MOD p] := by
    simpa [coefficient] using (Nat.ModEq.refl 78557).add h1
  have hp1 : 1 < p := by
    by_contra hle
    have h01 : p = 0 ∨ p = 1 := by omega
    rcases h01 with rfl | rfl
    · norm_num at hp_dvd
    · rw [Nat.mod_one] at hpow
      omega
  have h2m : 2 ^ m ≡ 1 [MOD p] := by
    rw [Nat.ModEq, hpow, Nat.mod_eq_of_lt hp1]
  have h2pow : 2 ^ (m * q + r) ≡ 2 ^ r [MOD p] := by
    rw [pow_add, pow_mul]
    simpa using (h2m.pow q).mul_right (2 ^ r)
  have htot : coefficient j * 2 ^ (m * q + r) + 1 ≡ 78557 * 2 ^ r + 1 [MOD p] :=
    (hc.mul h2pow).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (htot.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hrem)))

private lemma not_prime_of_small_dvd (j n p : ℕ) (hp1 : 1 < p) (hp_lt : p < 78558)
    (hdvd : p ∣ coefficient j * 2 ^ n + 1) :
    ¬ (coefficient j * 2 ^ n + 1).Prime := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hc : 78557 ≤ coefficient j := by
    unfold coefficient
    omega
  have hbig : 78558 ≤ coefficient j * 2 ^ n + 1 := by
    have hmul : 78557 * 1 ≤ coefficient j * 2 ^ n := Nat.mul_le_mul hc h2n
    omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  refine ⟨⟨39278 + 70050435 * j, by unfold coefficient; ring⟩, ?_⟩
  intro n
  by_cases h0 : n % 2 = 0
  · have hn : n = 2 * (n / 2) + 0 := by omega
    rw [hn]
    exact not_prime_of_small_dvd j (2 * (n / 2) + 0) 3 (by norm_num) (by norm_num)
      (mod_covering j 3 2 0 (n / 2) (by norm_num) (by norm_num) (by norm_num))
  · by_cases h1 : n % 4 = 1
    · have hn : n = 4 * (n / 4) + 1 := by omega
      rw [hn]
      exact not_prime_of_small_dvd j (4 * (n / 4) + 1) 5 (by norm_num) (by norm_num)
        (mod_covering j 5 4 1 (n / 4) (by norm_num) (by norm_num) (by norm_num))
    · by_cases h2 : n % 3 = 1
      · have hn : n = 3 * (n / 3) + 1 := by omega
        rw [hn]
        exact not_prime_of_small_dvd j (3 * (n / 3) + 1) 7 (by norm_num) (by norm_num)
          (mod_covering j 7 3 1 (n / 3) (by norm_num) (by norm_num) (by norm_num))
      · by_cases h3 : n % 12 = 11
        · have hn : n = 12 * (n / 12) + 11 := by omega
          rw [hn]
          exact not_prime_of_small_dvd j (12 * (n / 12) + 11) 13 (by norm_num) (by norm_num)
            (mod_covering j 13 12 11 (n / 12) (by norm_num) (by norm_num) (by norm_num))
        · by_cases h4 : n % 9 = 3
          · have hn : n = 9 * (n / 9) + 3 := by omega
            rw [hn]
            exact not_prime_of_small_dvd j (9 * (n / 9) + 3) 73 (by norm_num) (by norm_num)
              (mod_covering j 73 9 3 (n / 9) (by norm_num) (by norm_num) (by norm_num))
          · by_cases h5 : n % 18 = 15
            · have hn : n = 18 * (n / 18) + 15 := by omega
              rw [hn]
              exact not_prime_of_small_dvd j (18 * (n / 18) + 15) 19 (by norm_num) (by norm_num)
                (mod_covering j 19 18 15 (n / 18) (by norm_num) (by norm_num) (by norm_num))
            · have h6 : n % 36 = 27 := by omega
              have hn : n = 36 * (n / 36) + 27 := by omega
              rw [hn]
              exact not_prime_of_small_dvd j (36 * (n / 36) + 27) 37 (by norm_num) (by norm_num)
                (mod_covering j 37 36 27 (n / 36) (by norm_num) (by norm_num) (by norm_num))
