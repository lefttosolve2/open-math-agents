import OMAStatements.S_mo_135887

theorem OMA.solution : type_of% @OMA.S_mo_135887.main := by
  refine ⟨⟨Real.sqrt 2, ?_, irrational_sqrt_two, 1 / 5, by norm_num, ?_⟩, ⟨1 / 3, 1 / 4, by norm_num, ?_⟩⟩
  · exact ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2,
      by simp⟩
  · intro p q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs1 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs3 : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsmall : 1 / 5 / (q : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    by_cases hbig : 1 ≤ |Real.sqrt 2 - p / q|
    · linarith
    replace hbig := not_le.mp hbig
    rw [abs_lt] at hbig
    set y : ℝ := p / q with hy
    have hne : (2 : ℤ) * q ^ 2 - p ^ 2 ≠ 0 := by
      intro h
      have h' : ((p : ℝ) / q) ^ 2 = 2 := by
        have : (p : ℝ) ^ 2 = 2 * q ^ 2 := by exact_mod_cast (sub_eq_zero.mp h).symm
        rw [div_pow, this]; field_simp
      apply irrational_sqrt_two
      refine ⟨|(p : ℚ) / q|, ?_⟩
      push_cast
      rw [← h', Real.sqrt_sq_eq_abs]
    have h1 : (1 : ℝ) ≤ |(((2 : ℤ) * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hkey : |Real.sqrt 2 - y| * (Real.sqrt 2 + y) * q ^ 2 =
        |(((2 : ℤ) * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
      have hpos : 0 < Real.sqrt 2 + y := by linarith
      rw [← abs_of_pos hpos, ← abs_mul, ← abs_of_pos (by positivity : (0:ℝ) < q ^ 2), ← abs_mul]
      congr 1
      rw [hy]; push_cast; field_simp; nlinarith [hs2]
    have hpos : 0 < Real.sqrt 2 + y := by linarith
    have hlt : Real.sqrt 2 + y < 5 := by linarith
    have hd : 0 ≤ |Real.sqrt 2 - y| := abs_nonneg _
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hd (by positivity : (0:ℝ) ≤ q ^ 2))]
  · intro p k
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have hne : (2 : ℤ) ^ k - 3 * p ≠ 0 := by
      intro h
      have : (3 : ℤ) ∣ 2 ^ k := ⟨p, by linarith⟩
      have := (Int.prime_three.dvd_of_dvd_pow this)
      norm_num at this
    have h1 : (1 : ℝ) ≤ |((2 : ℤ) ^ k - 3 * p : ℤ)| := by
      exact_mod_cast Int.one_le_abs hne
    have heq : (1 / 3 : ℝ) - p / 2 ^ k = (((2 : ℤ) ^ k - 3 * p : ℤ) : ℝ) / (3 * 2 ^ k) := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < 3 * 2 ^ k), lt_div_iff₀ (by positivity)]
    calc (1 / 4 : ℝ) / 2 ^ k * (3 * 2 ^ k) = 3 / 4 := by field_simp
      _ < 1 := by norm_num
      _ ≤ _ := by rw [Int.cast_abs] at h1; exact h1
