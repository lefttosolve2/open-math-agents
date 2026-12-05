import OMAStatements.S_arxiv_1902_01819

open OMA.S_arxiv_1902_01819 Polynomial

private lemma coef_palindromes (q : ℚ) (hq : q ≠ 0) : ∀ n : ℕ,
    aeval q (Coef n 0) = q ^ (2 * (n : ℤ)) * aeval q⁻¹ (Coef n 0) ∧
    aeval q (Coef n 1) = -(q ^ (2 * (n : ℤ) - 1)) * aeval q⁻¹ (Coef n 1) ∧
    aeval q (Coef n 2) = -(q ^ (2 * (n : ℤ) - 1)) * aeval q⁻¹ (Coef n 2) ∧
    aeval q (Coef n 3) = q ^ (2 * (n : ℤ) - 2) * aeval q⁻¹ (Coef n 3) ∧
    aeval q (Coef n 4) = q ^ (2 * (n : ℤ) - 2) * aeval q⁻¹ (Coef n 4) ∧
    aeval q (Coef n 5) = -(q ^ (2 * (n : ℤ) - 3)) * aeval q⁻¹ (Coef n 5) := by
  intro n
  induction n with
  | zero =>
    simp [Coef]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
    have hc0 : Coef (n + 1) 0 = X ^ 2 * Coef n 4 - X * (X - 1) * Coef n 1 := rfl
    have hc1 : Coef (n + 1) 1 = -(X - 1) ^ 2 * Coef n 1 - (X - 1) * Coef n 0 + X ^ 2 * Coef n 5 := rfl
    have hc2 : Coef (n + 1) 2 = X * Coef n 1 := rfl
    have hc3 : Coef (n + 1) 3 = (X - 1) * Coef n 1 + Coef n 0 := rfl
    have hc4 : Coef (n + 1) 4 = -(X - 1) * Coef n 2 + X * Coef n 3 - (X - 1) ^ 2 * Coef n 4 + X * (X - 1) * Coef n 5 := rfl
    have hc5 : Coef (n + 1) 5 = Coef n 2 + (X - 1) * Coef n 4 := rfl
    set p : ℚ := q ^ (2 * (n : ℤ))
    have hp1 : q ^ (2 * (n : ℤ) - 1) = p / q := by
      rw [zpow_sub₀ hq, zpow_one]
    have hp2 : q ^ (2 * (n : ℤ) - 2) = p / q ^ 2 := by
      rw [zpow_sub₀ hq]; norm_cast
    have hp3 : q ^ (2 * (n : ℤ) - 3) = p / q ^ 3 := by
      rw [zpow_sub₀ hq]; norm_cast
    have hn0 : q ^ (2 * ((n + 1 : ℕ) : ℤ)) = p * q ^ 2 := by
      have he : 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by omega
      rw [he, zpow_add₀ hq]; norm_cast
    have hn1 : q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1) = p * q := by
      have he : 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 := by omega
      rw [he, zpow_add₀ hq, zpow_one]
    have hn2 : q ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) = p := by
      have he : 2 * ((n + 1 : ℕ) : ℤ) - 2 = 2 * (n : ℤ) := by omega
      rw [he]
    have hn3 : q ^ (2 * ((n + 1 : ℕ) : ℤ) - 3) = p / q := by
      have he : 2 * ((n + 1 : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 1 := by omega
      rw [he, hp1]
    rw [hp1] at h1 h2
    rw [hp2] at h3 h4
    rw [hp3] at h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc0, hn0]
      simp only [map_sub, map_mul, map_pow, map_one, aeval_X]
      rw [h4, h1]; field_simp; ring
    · rw [hc1, hn1]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, aeval_X]
      rw [h1, h0, h5]; field_simp; ring
    · rw [hc2, hn1]
      simp only [map_mul, aeval_X]
      rw [h1]; field_simp
    · rw [hc3, hn2]
      simp only [map_add, map_sub, map_mul, map_one, aeval_X]
      rw [h1, h0]; field_simp; ring
    · rw [hc4, hn2]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, aeval_X]
      rw [h2, h3, h4, h5]; field_simp; ring
    · rw [hc5, hn3]
      simp only [map_add, map_sub, map_mul, map_one, aeval_X]
      rw [h2, h4]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := coef_palindromes q hq n
  have e0 : q ^ (2 * (n : ℤ)) = q ^ (2 * n) := by
    rw [← zpow_natCast]; norm_cast
  have e1 : q ^ (2 * (n : ℤ) - 1) = q ^ (2 * n - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have e2 : q ^ (2 * (n : ℤ) - 2) = q ^ (2 * n - 2) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [e0] at h0
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩
