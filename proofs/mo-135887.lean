import OMAStatements.S_mo_135887
theorem three_ndvd (p : ℤ) (k : ℕ) : (2 : ℤ) ^ k - 3 * p ≠ 0 := by
  intro h
  have h3 : ((3 : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := ⟨p, by push_cast; linarith⟩
  rw [Int.natCast_dvd_natCast] at h3
  have := Nat.prime_three.dvd_of_dvd_pow h3
  omega
theorem OMA.solution : type_of% @OMA.S_mo_135887.main := by
  refine ⟨1 / 3, 1 / 4, by norm_num, fun p k => ?_⟩
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hne := three_ndvd p k
  have h1 : (1 : ℝ) ≤ |(2 : ℝ) ^ k - 3 * p| := by
    have : (1 : ℤ) ≤ |(2 : ℤ) ^ k - 3 * p| := Int.one_le_abs hne
    have h2 : ((|(2 : ℤ) ^ k - 3 * p| : ℤ) : ℝ) = |(2 : ℝ) ^ k - 3 * p| := by push_cast; rfl
    rw [← h2]; exact_mod_cast this
  have heq : (1 / 3 : ℝ) - p / 2 ^ k = ((2 : ℝ) ^ k - 3 * p) / (3 * 2 ^ k) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * 2 ^ k)]
  rw [div_lt_div_iff₀ hk (by positivity)]
  nlinarith
