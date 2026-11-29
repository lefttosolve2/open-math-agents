import OMAStatements.S_mo_134290

-- Credit: @Oceanswave
/-! Direct proof of `mo-134290`: interpolation values, `C^1` gluing at `x = 3`, and positivity on `(-∞, 3]` for the Hofstadter Q cubic. -/

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have hsq : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have hq : 2 * a ^ 2 - 9 * a - 1 = 0 := by rw [ha]; linear_combination hsq / 8
  have ha_neg : a < 0 := by linarith [show 9 < Real.sqrt 89 by nlinarith [hsq, Real.sqrt_nonneg 89]]
  have ha_lb : -1 / 4 < a := by linarith [show Real.sqrt 89 < 10 by nlinarith [hsq, Real.sqrt_nonneg 89]]
  have hp1 : p 1 = 1 := by rw [hp 1]; ring
  have hp2 : p 2 = 1 := by rw [hp 2]; ring
  have hdp : ∀ x, deriv p x = 3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2) := fun x => by
    have hd := ((((hasDerivAt_pow 3 x).const_mul a).fun_add ((hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a))).fun_add
      ((hasDerivAt_id' x).const_mul (11 * a - 3 / 2))).fun_add (hasDerivAt_const x (2 - 6 * a))
    rw [show p = fun t : ℝ => a * t ^ 3 + (1 / 2 - 6 * a) * t ^ 2 + (11 * a - 3 / 2) * t + (2 - 6 * a) from
      funext fun t => by rw [hp t]; ring, hd.deriv]; norm_num; ring
  refine ⟨hp1, hp2, ?_, ?_, fun x hx => ?_⟩
  · rw [hp1, hp2, show (3 - 1 : ℝ) = 2 by norm_num, hp2, hp 3]; ring
  · rw [hp1, hp2, show (3 - 1 : ℝ) = 2 by norm_num, hdp 3, hdp 2, hdp 1]; linear_combination -hq / 2
  · by_cases h12 : 1 < x ∧ x < 2
    · have h1 : 0 ≤ 1 / 2 - a * (x - 3) := by linarith [mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ x - 1 by linarith [h12.1]), show 1 / 2 - a * (x - 3) = (1 / 2 + 2 * a) + (-a) * (x - 1) by ring]
      linarith [mul_nonneg h1 (mul_nonneg (show 0 ≤ x - 1 by linarith [h12.1]) (show 0 ≤ 2 - x by linarith [h12.2])), sq_nonneg (x - 3 / 2), show p x = (1 / 2 - a * (x - 3)) * ((x - 1) * (2 - x)) + (x - 3 / 2) ^ 2 + 3 / 4 by rw [hp x]; ring]
    · have h2 : 0 ≤ (x - 1) * (x - 2) := (le_or_gt x 1).elim (fun h => mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (fun h => mul_nonneg (by linarith) (by linarith [not_lt.mp (not_and.mp h12 h)]))
      linarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha_neg.le (show x - 3 ≤ 0 by linarith)) h2, sq_nonneg (x - 3 / 2), show p x = (a * (x - 3)) * ((x - 1) * (x - 2)) + (1 / 2) * (x - 3 / 2) ^ 2 + 7 / 8 by rw [hp x]; ring]
