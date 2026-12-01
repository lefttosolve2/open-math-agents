import OMAStatements.S_mo_414796

private theorem logPowLt {a b m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log (a : ℝ) < (n : ℝ) * Real.log (b : ℝ) := by
  have hreal : ((a : ℝ) ^ m) < (b : ℝ) ^ n := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_lt_log (by positivity) hreal

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  -- Clear the decimal denominators by comparing positive integer powers.
  have hLower : (45126 : ℕ) ^ 3657 < (6436343 : ℕ) ^ 2500 := by decide +kernel
  have hUpper : (6436343 : ℕ) ^ 10000 < (45126 : ℕ) ^ 14629 := by decide +kernel
  have hlo := logPowLt (by decide) hLower
  have hhi := logPowLt (by decide) hUpper
  have hx : (23 : ℝ) ^ 5 = 6436343 := by norm_num
  have hy : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
  have hpos : 0 < Real.log (45126 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨by norm_num, ?_⟩
  rw [hx, hy]
  constructor
  · apply (lt_div_iff₀ hpos).2
    norm_num at hlo
    linarith
  · apply (div_lt_iff₀ hpos).2
    norm_num at hhi
    linarith
