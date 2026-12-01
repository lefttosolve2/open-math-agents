import OMAStatements.S_mo_414796

/-!
`23 ^ 5 = 6436343` and `2 * 23 * 9 * 109 = 45126`. The two bounds on the quotient of logarithms
amount to `45126 ^ 14628 < 6436343 ^ 10000 < 45126 ^ 14629`, a comparison of natural numbers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  have hlo : (45126 : ℕ) ^ 14628 < 6436343 ^ 10000 := by decide +kernel
  have hhi : (6436343 : ℕ) ^ 10000 < 45126 ^ 14629 := by decide +kernel
  have hlo2 : (45126 : ℝ) ^ 14628 < 6436343 ^ 10000 := by exact_mod_cast hlo
  have hhi2 : (6436343 : ℝ) ^ 10000 < 45126 ^ 14629 := by exact_mod_cast hhi
  have hM : (0 : ℝ) < Real.log 45126 := Real.log_pos (by norm_num)
  have k1 : (14628 : ℝ) * Real.log 45126 < 10000 * Real.log 6436343 := by
    have h := Real.log_lt_log (by positivity) hlo2
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have k2 : (10000 : ℝ) * Real.log 6436343 < 14629 * Real.log 45126 := by
    have h := Real.log_lt_log (by positivity) hhi2
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have e1 : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
  have e2 : (23 : ℝ) ^ 5 = 6436343 := by norm_num
  rw [e1, e2]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hM]
    linarith
  · rw [div_lt_iff₀ hM]
    linarith
