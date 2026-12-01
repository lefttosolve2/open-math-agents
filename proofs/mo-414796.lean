import OMAStatements.S_mo_414796

-- Problem: Baby $abc$ conjecture for $n$-th roots
-- Upstream: formal-conjectures statements/mo-414796.lean:0 (declaration OMA.S_mo_414796.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

private theorem log_mul_lt_of_nat_pow_lt {a b m n : ℕ}
    (ha : 0 < (a : ℝ)) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log a < (n : ℝ) * Real.log b := by
  have hreal : (a : ℝ) ^ m < (b : ℝ) ^ n := by
    exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_lt_log (pow_pos ha m) hreal

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  constructor
  · norm_num
  rw [show (23 : ℝ) ^ 5 = 6436343 by norm_num,
    show (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 by norm_num]
  have hDen : 0 < Real.log (45126 : ℝ) := Real.log_pos (by norm_num)
  -- The ratios 177/121 and 256/175 bound the logarithm quotient.
  have hLowerPow : (45126 : ℕ) ^ 177 < 6436343 ^ 121 := by decide
  have hUpperPow : (6436343 : ℕ) ^ 175 < 45126 ^ 256 := by decide
  have hLower : 177 * Real.log (45126 : ℝ) < 121 * Real.log (6436343 : ℝ) := by
    simpa only [Nat.cast_ofNat] using log_mul_lt_of_nat_pow_lt (by norm_num) hLowerPow
  have hUpper : 175 * Real.log (6436343 : ℝ) < 256 * Real.log (45126 : ℝ) := by
    simpa only [Nat.cast_ofNat] using log_mul_lt_of_nat_pow_lt (by norm_num) hUpperPow
  constructor
  · apply (lt_div_iff₀ hDen).2
    linarith only [hLower, hDen]
  · apply (div_lt_iff₀ hDen).2
    linarith only [hUpper, hDen]

