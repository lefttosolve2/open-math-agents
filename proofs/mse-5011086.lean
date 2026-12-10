import OMAStatements.S_mse_5011086

namespace OMA.S_mse_5011086

private lemma two_pow_even_mod (m : ℕ) : 2^(2*m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h, pow_add, Nat.mul_mod, ih]
    norm_num

private lemma two_pow_odd_mod (m : ℕ) : 2^(2*m+1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even_mod]

private lemma two_pow_mod_three (k : ℕ) : 2^k % 3 = if k % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h]
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := by
      refine ⟨k / 2, ?_⟩
      have h2 : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr h
      have := Nat.div_mul_cancel h2
      omega
    rw [hm, two_pow_even_mod]
  · rw [if_neg (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := by
      refine ⟨k / 2, ?_⟩
      have := Nat.div_add_mod k 2
      omega
    rw [hm, two_pow_odd_mod]

private lemma two_pow_two_mul (j : ℕ) : 2^(2*j) = 4^j := by
  have h : (2:ℕ)^2 = 4 := by norm_num
  rw [pow_mul, h]

private lemma four_pow_mod_three (j : ℕ) : 4^j % 3 = 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma three_dvd_four_pow_sub_one (j : ℕ) : 3 ∣ 4^j - 1 := by
  have h := four_pow_mod_three j
  have key : 4^j = 3 * (4^j / 3) + 1 := by
    have := Nat.div_add_mod (4^j) 3
    omega
  exact ⟨4^j / 3, by omega⟩

end OMA.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have hmod : 2^k % 3 = 1 := by
      rw [← hk, Nat.add_mod, Nat.mul_mod]
      norm_num
    rw [OMA.S_mse_5011086.two_pow_mod_three] at hmod
    have hk2 : k % 2 = 0 := by
      by_contra h
      rw [if_neg h] at hmod
      omega
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := by
      refine ⟨k / 2, ?_⟩
      have h2 : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr hk2
      have := Nat.div_mul_cancel h2
      omega
    rw [hj] at hk
    refine ⟨j, ?_, ?_⟩
    · by_contra h
      have hjle : j ≤ 1 := by omega
      have h2j : 2 * j ≤ 2 := by omega
      have hle : 2^(2*j) ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) h2j
      have h4 : 2^2 = 4 := by norm_num
      rw [h4] at hle
      omega
    · rw [OMA.S_mse_5011086.two_pow_two_mul] at hk
      have h3 : 3 * n = 4^j - 1 := by
        have : 1 ≤ 4^j := by
          have : 0 < 4^j := pow_pos (by norm_num : (0:ℕ) < 4) j
          omega
        omega
      rw [← h3, Nat.mul_comm 3 n]
      exact (Nat.mul_div_cancel n (by norm_num : 0 < 3)).symm
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨2 * j, ?_⟩
    rw [OMA.S_mse_5011086.two_pow_two_mul, hj2]
    have hdvd := OMA.S_mse_5011086.three_dvd_four_pow_sub_one j
    have hmul := Nat.mul_div_cancel' hdvd
    have hge : 1 ≤ 4^j := by
      have : 0 < 4^j := pow_pos (by norm_num : (0:ℕ) < 4) j
      omega
    omega
