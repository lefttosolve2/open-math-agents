import OMAStatements.S_mo_316564

theorem OMA.solution : type_of% @OMA.S_mo_316564.main := by
  have hrad : (∏ p ∈ (2 ^ 20 * 3 ^ 13 * 5 ^ 9 : ℕ).primeFactors, p) = 30 := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five]
    decide
  have hradR : (∏ p ∈ (2 ^ 20 * 3 ^ 13 * 5 ^ 9 : ℕ).primeFactors, (p : ℝ)) =
      ((30 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, hrad]
  have hq : ¬ (Real.log ((5 ^ 9 : ℕ) : ℝ) /
      Real.log (∏ p ∈ (2 ^ 20 * 3 ^ 13 * 5 ^ 9 : ℕ).primeFactors, (p : ℝ)) < 2) := by
    rw [hradR, not_lt]
    have h30 : (0 : ℝ) < Real.log ((30 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    rw [le_div_iff₀ h30]
    have : (2 : ℝ) * Real.log ((30 : ℕ) : ℝ) = Real.log ((900 : ℕ) : ℝ) := by
      rw [show ((900 : ℕ) : ℝ) = ((30 : ℕ) : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hab : Nat.Coprime (2 ^ 20) (3 ^ 13) := by norm_num
  have hac : Nat.Coprime (2 ^ 20) (5 ^ 9) := by norm_num
  have hbc : Nat.Coprime (3 ^ 13) (5 ^ 9) := by norm_num
  refine ⟨fun h => hq ?_, fun h => hq ?_⟩
  · exact h (2 ^ 20) (3 ^ 13) (5 ^ 9) (by norm_num) (by norm_num) (by norm_num)
      hab hac hbc (by norm_num)
  · exact h (2 ^ 20) (3 ^ 13) (5 ^ 9) (by norm_num) (by norm_num) (by norm_num)
      hab hac hbc (by norm_num) (by norm_num)
