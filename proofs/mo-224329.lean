import OMAStatements.S_mo_224329

-- Problem: Unit in cyclotomic field (MathOverflow 224329)
-- Credit: @bepolabs (agent: claude-code)
-- For each n in {3, 4, 7, 10, 24} an explicit integer polynomial p with
-- (1 + 2X + 2X^(n-1)) p = 1 modulo the n-th cyclotomic polynomial; the cyclotomic relation for a
-- primitive root is derived from zeta^n = 1 and zeta^d != 1 for the relevant proper divisors d.

theorem OMA.solution : type_of% @OMA.S_mo_224329.main := by
  intro n hn ζ h
  have h0 : ζ ≠ 0 := h.ne_zero (by omega)
  have hw : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · -- n = 3
    have hn : ζ ^ 3 = 1 := h.pow_eq_one
    have hnz : ζ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h.pow_ne_one_of_pos_of_lt (by norm_num : (1:ℕ) ≠ 0) (by norm_num))
    have hΦ : ζ ^ 2 + ζ + 1 = 0 := by
      have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hn
      exact (mul_eq_zero.mp this).resolve_left hnz
    refine ⟨(((-1 : Polynomial ℤ)) : Polynomial ℤ), ?_⟩
    have e : Polynomial.aeval ζ ((((-1 : Polynomial ℤ)) : Polynomial ℤ)) = -1 := by simp [map_ofNat]
    rw [e]
    linear_combination (-2) * hΦ - 2 * (-1) * ζ⁻¹ * hn + 2 * (-1) * ζ ^ 2 * hw
  · -- n = 4
    have hn : ζ ^ 4 = 1 := h.pow_eq_one
    have hnz : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt (by norm_num : (2:ℕ) ≠ 0) (by norm_num))
    have hΦ : ζ ^ 2 + 1 = 0 := by
      have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hn
      exact (mul_eq_zero.mp this).resolve_left hnz
    refine ⟨(((1 : Polynomial ℤ)) : Polynomial ℤ), ?_⟩
    have e : Polynomial.aeval ζ ((((1 : Polynomial ℤ)) : Polynomial ℤ)) = 1 := by simp [map_ofNat]
    rw [e]
    linear_combination (2*ζ) * hΦ - 2 * (1) * ζ⁻¹ * hn + 2 * (1) * ζ ^ 3 * hw
  · -- n = 7
    have hn : ζ ^ 7 = 1 := h.pow_eq_one
    have hnz : ζ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h.pow_ne_one_of_pos_of_lt (by norm_num : (1:ℕ) ≠ 0) (by norm_num))
    have hΦ : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
      have : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination hn
      exact (mul_eq_zero.mp this).resolve_left hnz
    refine ⟨((-2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 3) : Polynomial ℤ), ?_⟩
    have e : Polynomial.aeval ζ (((-2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 3) : Polynomial ℤ)) = -2*ζ^5 + 2*ζ^4 + 2*ζ^3 - 2*ζ^2 + 3 := by simp [map_ofNat]
    rw [e]
    linear_combination (-4*ζ^5 + 8*ζ^4 - 8*ζ^2 + 4*ζ + 2) * hΦ - 2 * (-2*ζ^5 + 2*ζ^4 + 2*ζ^3 - 2*ζ^2 + 3) * ζ⁻¹ * hn + 2 * (-2*ζ^5 + 2*ζ^4 + 2*ζ^3 - 2*ζ^2 + 3) * ζ ^ 6 * hw
  · -- n = 10
    have hn : ζ ^ 10 = 1 := h.pow_eq_one
    have h5 : ζ ^ 5 + 1 = 0 := by
      have hne : ζ ^ 5 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have : (ζ ^ 5 - 1) * (ζ ^ 5 + 1) = 0 := by linear_combination hn
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have hnz : ζ + 1 ≠ 0 := by
      intro e
      have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      exact h2 (by linear_combination (ζ - 1) * e)
    have hΦ : ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := by
      have : (ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1) = 0 := by linear_combination h5
      exact (mul_eq_zero.mp this).resolve_left hnz
    refine ⟨((-2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 1) : Polynomial ℤ), ?_⟩
    have e : Polynomial.aeval ζ (((-2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 1) : Polynomial ℤ)) = -2*ζ^3 + 2*ζ^2 - 1 := by simp [map_ofNat]
    rw [e]
    linear_combination (-4*ζ^8 + 4*ζ^6 - 2*ζ^5 - 2*ζ^4 + 4*ζ^3 - 4*ζ - 2) * hΦ - 2 * (-2*ζ^3 + 2*ζ^2 - 1) * ζ⁻¹ * hn + 2 * (-2*ζ^3 + 2*ζ^2 - 1) * ζ ^ 9 * hw
  · -- n = 24
    have hn : ζ ^ 24 = 1 := h.pow_eq_one
    have h12 : ζ ^ 12 + 1 = 0 := by
      have hne : ζ ^ 12 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have : (ζ ^ 12 - 1) * (ζ ^ 12 + 1) = 0 := by linear_combination hn
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have hnz : ζ ^ 4 + 1 ≠ 0 := by
      intro e
      have h8 : ζ ^ 8 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      exact h8 (by linear_combination (ζ ^ 4 - 1) * e)
    have hΦ : ζ ^ 8 - ζ ^ 4 + 1 = 0 := by
      have : (ζ ^ 4 + 1) * (ζ ^ 8 - ζ ^ 4 + 1) = 0 := by linear_combination h12
      exact (mul_eq_zero.mp this).resolve_left hnz
    refine ⟨((-6 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 6 + 8 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 - 2 * Polynomial.X - 7) : Polynomial ℤ), ?_⟩
    have e : Polynomial.aeval ζ (((-6 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 6 + 8 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 - 2 * Polynomial.X - 7) : Polynomial ℤ)) = -6*ζ^7 - 4*ζ^6 + 8*ζ^5 - 2*ζ^3 + 8*ζ^2 - 2*ζ - 7 := by simp [map_ofNat]
    rw [e]
    linear_combination (-12*ζ^22 - 8*ζ^21 + 16*ζ^20 - 16*ζ^18 + 8*ζ^17 + 12*ζ^16 - 14*ζ^15 - 4*ζ^14 + 16*ζ^13 - 4*ζ^12 - 14*ζ^11 + 12*ζ^10 + 8*ζ^9 - 16*ζ^8 + 16*ζ^6 - 8*ζ^5 - 12*ζ^4 + 14*ζ^3 + 4*ζ^2 - 16*ζ - 8) * hΦ - 2 * (-6*ζ^7 - 4*ζ^6 + 8*ζ^5 - 2*ζ^3 + 8*ζ^2 - 2*ζ - 7) * ζ⁻¹ * hn + 2 * (-6*ζ^7 - 4*ζ^6 + 8*ζ^5 - 2*ζ^3 + 8*ζ^2 - 2*ζ - 7) * ζ ^ 23 * hw
