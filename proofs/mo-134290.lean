import OMAStatements.S_mo_134290

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have h₁ : p 1 = 1 := by rw [hp]; ring
  have h₂ : p 2 = 1 := by rw [hp]; ring
  have h₃ : p 3 = 2 := by rw [hp]; ring
  have hs : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ Real.sqrt 89 := Real.sqrt_nonneg _
  have ha₀ : a < 0 := by
    rw [ha]
    nlinarith
  have ha₁ : -(1 / 4) < a := by
    rw [ha]
    nlinarith
  have hquad : 2 * a ^ 2 - 9 * a - 1 = 0 := by
    rw [ha]
    nlinarith
  have hd (x : ℝ) : deriv p x =
      3 * a * x ^ 2 + 2 * (1 / 2 - 6 * a) * x + (11 * a - 3 / 2) := by
    rw [show p = fun y => a * y ^ 3 + (1 / 2 - 6 * a) * y ^ 2 +
      (11 * a - 3 / 2) * y + 2 - 6 * a from funext hp]
    have hpow (n : ℕ) : HasDerivAt (fun y : ℝ => y ^ n)
        ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
    convert (((((hpow 3).const_mul a).add
      ((hpow 2).const_mul (1 / 2 - 6 * a))).add
      ((hasDerivAt_id x).const_mul (11 * a - 3 / 2))).add_const 2).sub_const
      (6 * a) |>.deriv using 1 <;> norm_num
    ring
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · rw [h₁, h₂, h₃]
    norm_num [h₂]
  · rw [h₁, h₂]
    norm_num only [show (3 : ℝ) - 1 = 2 by norm_num]
    simp only [hd]
    nlinarith
  · intro x hx
    rw [hp, show a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 +
      (11 * a - 3 / 2) * x + 2 - 6 * a =
      1 + (x - 1) * (x - 2) * (1 / 2 + a * (x - 3)) by ring]
    have hf : 0 ≤ 1 / 2 + a * (x - 3) := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ha₀.le (sub_nonpos.mpr hx)]
    by_cases h : 0 ≤ (x - 1) * (x - 2)
    · linarith [mul_nonneg h hf]
    · have hx₁ : 1 ≤ x := by
        by_contra! hh
        exact h (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      have hf₁ : 1 / 2 + a * (x - 3) ≤ 1 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha₀.le (sub_nonneg.mpr hx₁)]
      have hb : -(1 / 4) ≤ (x - 1) * (x - 2) := by
        nlinarith [sq_nonneg (x - 3 / 2)]
      nlinarith [mul_le_mul_of_nonpos_left hf₁ (lt_of_not_ge h).le]
