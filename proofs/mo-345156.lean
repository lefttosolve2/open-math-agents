import OMAStatements.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hSlice (x y : ℝ) :
      HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2) ^ 2) (4 * x * (x ^ 2 + y ^ 2)) x := by
    have hCoeff : 2 * (x ^ 2 + y ^ 2) * (2 * x) = 4 * x * (x ^ 2 + y ^ 2) := by ring
    rw [← hCoeff]
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)).fun_pow 2
  have hRadiusZero (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)]
    simp only [sq_eq_zero_iff]
  have hAxisFirst : (fun x : ℝ => deriv (fun t : ℝ => (t ^ 2) ^ 2) x) =
      (fun x : ℝ => 4 * x ^ 3) := by
    funext x
    calc
      _ = 4 * x * (x ^ 2 + (0 : ℝ) ^ 2) := by
        simpa only [zero_pow two_ne_zero, add_zero] using (hSlice x 0).deriv
      _ = _ := by ring
  have hAxisSecond : deriv (fun x : ℝ => deriv (fun t : ℝ => (t ^ 2) ^ 2) x) 0 = 0 := by
    rw [hAxisFirst, deriv_const_mul_field, deriv_pow_field]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_345156.f
    fun_prop
  · intro x y
    exact ⟨hSlice x y, by simpa only [OMA.S_mo_345156.f, add_comm] using hSlice y x⟩
  · intro x y
    change 0 ≤ (x ^ 2 + y ^ 2) ^ 2 ∧
      ((x ^ 2 + y ^ 2) ^ 2 = 0 ↔ x = 0 ∧ y = 0) ∧
      (x ^ 2 + y ^ 2 ≤ 1 → (x ^ 2 + y ^ 2) ^ 2 ≤ 1) ∧
      (x ^ 2 + y ^ 2 = 1 → (x ^ 2 + y ^ 2) ^ 2 = 1)
    refine ⟨sq_nonneg _, sq_eq_zero_iff.trans (hRadiusZero x y), ?_, ?_⟩
    · intro h
      simpa only [one_pow] using pow_le_pow_left₀ (add_nonneg (sq_nonneg x) (sq_nonneg y)) h 2
    · intro h
      rw [h, one_pow]
  · intro x y
    constructor
    · intro hGradient
      by_cases h : x ^ 2 + y ^ 2 = 0
      · exact (hRadiusZero x y).mp h
      · simpa [mul_eq_zero, h] using hGradient
    · rintro ⟨rfl, rfl⟩
      simp
  · simpa only [OMA.S_mo_345156.f, zero_pow two_ne_zero, add_zero] using hAxisSecond
  · simpa only [OMA.S_mo_345156.f, zero_pow two_ne_zero, zero_add] using hAxisSecond
